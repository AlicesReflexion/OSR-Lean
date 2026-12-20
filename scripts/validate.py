# /// script
# requires-python = ">=3.11"
# dependencies = ["jsonschema-rs>=0.26"]
# ///
"""Validate exported rule sets against the interchange schema (`just validate`).

    uv run --script scripts/validate.py SCHEMA FILE...

Uses jsonschema-rs, a Rust validator (seconds where check-jsonschema took minutes), with format
checking.  Prints the first errors of each invalid file and exits 1 if any file is invalid or
is not JSON.
"""
import json
import sys
import time

import jsonschema_rs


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
        bad += bool(errors)
        print(f"{path}: {'INVALID' if errors else 'ok'} ({time.monotonic() - start:.2f} s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
