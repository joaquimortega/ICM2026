# Vendored code

| Folder | From | Commit | Changes |
|---|---|---|---|
| `PointEvaluation/` (25 files) | the formalization of MR4802989, *Point evaluation in Paley–Wiener spaces* (`joaquimortega/MR4802989`) | `672d7c6724a2791cf6e01c4411867366381f2702` | none; only the modules needed here were copied (not `DeBranges*`, `Duality*`, `Harnack`, `Quotient`) |
| `HormanderBernhardsson/` (11 files) | the formalization of MR5028029, *The Hörmander–Bernhardsson extremal function: a preliminary study* (`joaquimortega/MR5028029`) | `6fe24ac582c15aa1bda18f2ed033474d27fb29d0` | its own copy `PointEval/` was dropped, and the imports `HormanderBernhardsson.PointEval.*` became `PointEvaluation.*` |
| `scripts/` | AnalysisToolkit `consumer/` | tag `v0.5.0` | none |

The licence of all of them is Apache 2.0, with the same author. The library AnalysisToolkit (tag `v0.5.0`) is a dependency and is not copied.
