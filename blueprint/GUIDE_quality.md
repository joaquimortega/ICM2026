# Guide for the quality pass
All the modules are proved. The quality pass improves the code without changing what is proved. You work in **your own git worktree** (given in your task) and only in the files given to you. No git command that writes, no push.
The build rules of `GUIDE_impl.md` stay in force: `scripts/lbuild` (one build at a time for all the worktrees, memory cap; it waits for the lock), never `lake update`/`clean`/`cache`, no `leanchecker`, no change in `.lake/packages`.

**Fixed.** `HBFunction/Defs.lean`, `PointEvaluation/`, `HormanderBernhardsson/` (vendored); the names, statements and hypotheses of the theorems in `comparator/challenge.json`, and of the public declarations that files outside your list use (`grep`). If one of them should change, write it in the report.
Do not add `set_option`, `nolint`, `maxHeartbeats`, `native_decide`, axioms or `sorry`.

- **Q1, library duplicates.** For each general-purpose lemma (about `ℝ`, `ℝ≥0∞`, measures, polynomials, inner product spaces, …), private or not: search Mathlib, Tau Ceti and AnalysisToolkit
  (`grep` in `.lake/packages`, and `exact?` in a scratch file, one statement at a time) and use the library lemma if there is one. A timeout of `exact?` is not a proof of absence; say how many.
- **Q2, project duplicates.** The same argument twice in your files (or in another file of the project): one public lemma with docstring in the lowest module. If the other copy is in a file that is
  not yours, only report it.
- **Q3, hypotheses and imports.** Drop hypotheses that are not needed (private lemmas and helpers freely; public ones as above). Remove imports that are not used.
- **Q4, proofs.** The main work: `python3 scripts/long_proofs.py 80 HBFunction` lists the long proofs. Split proofs of more than 80 lines into named private lemmas that state a mathematical step (use the steps of the blueprint document). Do not split at arbitrary places.
  Replace non-terminal `simp` by `simp only` or a `have`. Remove `classical` and `have`s that are not used.
- **Q5, names and docstrings.** Mathlib naming conventions; every public declaration has a docstring that states the result; the module docstring says what the file proves and how, with the reference
  to the paper. Lines of at most 100 characters. Comments of work in progress go away.
- **Q6, blueprint.** At the end of `blueprint/Mxx_*.md` of your modules add a short section "Implementation notes": how the final proof differs from the document (only true differences), names that changed.

- **Q7, unused declarations.** Declarations of your files that nothing uses (neither the project nor `comparator/challenge.json`): remove them, except results that a reader expects in the file (list them).

Work in this order: Q4, Q5, Q7, Q3, Q1, Q2, Q6. Each file must build when you leave it. At the end: `scripts/lbuild` of your modules without warnings in your files; `python3 scratch/check_frozen.py` (`statements changed: 0`); `python3 scripts/check_binders.py` with your folder;
`python3 scripts/long_proofs.py 80 HBFunction` without your files. Report briefly, for each of Q1–Q7: what changed, what was checked and kept, with file and name; the number of timeouts of `exact?`; problems in files that are not yours.
