# /// script
# requires-python = ">=3.11"
# dependencies = ["jsonschema-rs>=0.26"]
# ///
"""Validate exported rule sets against the interchange schema (`just validate`).

    uv run --script scripts/validate.py SCHEMA FILE...

Also checks that every OpenMath symbol a rule uses is in the file's symbol table, without which a
reader must reject the file.

And that the number of upper parameters in front of the arguments of `rubi1#HypergeometricPFQ` is a
literal that fits them (OSR/Heads/HypergeometricPFQ.lean).

Uses jsonschema-rs, a Rust validator (seconds where check-jsonschema took minutes), with format
checking.  Prints the first errors of each invalid file and exits 1 if any file is invalid or
is not JSON.
"""
import json
import sys
import time

import jsonschema_rs


def missing_symbols(doc: dict) -> dict[str, str]:
    """The symbols a rule uses that the symbol table lacks, each with one rule that uses it."""
    table = {(s["cd"], s["name"]) for s in doc.get("symbols", [])}
    missing: dict[str, str] = {}
    for rule in doc.get("rules", []):
        stack = [rule["pattern"], rule["replacement"], rule["conditions"]]
        while stack:
            x = stack.pop()
            if isinstance(x, list):
                stack.extend(x)
            elif isinstance(x, dict):
                if x.get("kind") == "OMS" and (x["cd"], x["name"]) not in table:
                    missing.setdefault(f"{x['cd']}#{x['name']}", rule["id"])
                stack.extend(x.values())
    return missing


def bad_pfq(doc: dict) -> list[str]:
    """The rules with a `rubi1#HypergeometricPFQ` whose first argument is not a literal `p` with
    `2 p + 1` or more arguments behind it: `p` upper parameters, at least as many lower, and `z`.  The
    one other form with a meaning is ₃F₂: `p = 3` and 6 arguments."""
    bad = []
    for rule in doc.get("rules", []):
        stack = [rule["pattern"], rule["replacement"], rule["conditions"]]
        while stack:
            x = stack.pop()
            if isinstance(x, list):
                stack.extend(x)
            elif isinstance(x, dict):
                f = x.get("applicant")
                if isinstance(f, dict) and (f.get("cd"), f.get("name")) == ("rubi1", "HypergeometricPFQ"):
                    p, *rest = x.get("arguments") or [{}]
                    n = p.get("integer") if p.get("kind") == "OMI" else None
                    if type(n) is not int or n < 0 or (2 * n + 1 > len(rest) and (n, len(rest)) != (3, 6)):
                        bad.append(rule["id"])
                stack.extend(x.values())
    return sorted(set(bad))


def symbol(x) -> tuple | None:
    return (x.get("cd"), x.get("name")) if isinstance(x, dict) and x.get("kind") == "OMS" else None


def bad_operators(doc: dict) -> list[str]:
    """The rules with an `arith1#sum` or a `calculus1#diff` that does not have the form of the content
    dictionaries: `sum(integer_interval(a, b), λk. u)`, and `diff(λx. u)` with this one argument."""
    bad = set()
    for rule in doc.get("rules", []):
        stack = [rule["pattern"], rule["replacement"], rule["conditions"]]
        while stack:
            x = stack.pop()
            if isinstance(x, list):
                stack.extend(x)
            elif isinstance(x, dict):
                f, args = symbol(x.get("applicant")), x.get("arguments") or []
                kinds = [a.get("kind") for a in args]
                if f == ("arith1", "sum") and not (
                        len(args) == 2 and kinds[1] == "OMBIND" and len(args[0].get("arguments") or []) == 2
                        and symbol(args[0].get("applicant")) == ("interval1", "integer_interval")):
                    bad.add(rule["id"])
                if f == ("calculus1", "diff") and kinds != ["OMBIND"]:
                    bad.add(rule["id"])
                stack.extend(x.values())
    return sorted(bad)


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    schema_path, *files = argv
    with open(schema_path, encoding="utf-8") as f:
        validator = jsonschema_rs.validator_for(json.load(f), validate_formats=True)
    bad = 0
    for path in files:
        start = time.monotonic()
        try:
            with open(path, encoding="utf-8") as f:
                doc = json.load(f)
        except (OSError, ValueError) as e:
            print(f"{path}: INVALID (cannot read JSON: {e})")
            bad += 1
            continue
        errors = list(validator.iter_errors(doc))
        for e in errors[:5]:
            where = "/".join(str(k) for k in e.instance_path) or "(root)"
            print(f"{path}: at {where}: {e.message}")
        if len(errors) > 5:
            print(f"{path}: ... and {len(errors) - 5} more errors")
        missing = {} if errors else missing_symbols(doc)
        for s, rule in sorted(missing.items()):
            print(f"{path}: {s}, used by {rule}, is not in the symbol table")
        pfq = [] if errors else bad_pfq(doc)
        for rule in pfq:
            print(f"{path}: {rule}: the parameter count of rubi1#HypergeometricPFQ is not a literal in range")
        operators = [] if errors else bad_operators(doc)
        for rule in operators:
            print(f"{path}: {rule}: arith1#sum or calculus1#diff does not have the form of its content dictionary")
        failed = bool(errors or missing or pfq or operators)
        bad += failed
        print(f"{path}: {'INVALID' if failed else 'ok'} ({time.monotonic() - start:.2f} s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
