# Vendored Rubi source

`IntegrationUtilityFunctions.m` is Rubi's utility package, copied unchanged
from the Rubi 4.17.3.0 release, commit
`f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4` of
RuleBasedIntegration/Rubi (`Rubi/IntegrationUtilityFunctions.m`, SHA-256
`caf7824ad963137fad4d1c646880942cf0ce60a083310f05e45da5822b83fb52`). It is
MIT-licensed; the license is in [LICENSE](LICENSE).

`scripts/state_rubi_rules.py` states some Rubi predicates by their definitions
here (an `inlined:` finding names each one). So far that is
`PolyQ[u, x, n]`, defined at line 499 as
`PolyQ[u, x] && EqQ[Exponent[u, x], n] && NeQ[Coefficient[u, x, n], 0]`.

`IntBinomialQ`, `IntQuadraticQ`, and `IntLinearQ` are not defined in this
release. They come from Rubi's later maintenance revision, which is the source
of `data/rubi-rules.tsv`. The generator reads them as satisfied, with an
`integrability:` finding.
