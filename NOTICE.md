# Attribution, provenance and licensing

QingCaiA, 13 December 2026. OpenAI Codex contributed to the mathematical investigation, proofs, Lean implementation, software checks, source review, diagram and writing. This research note has not been peer reviewed.

* All code, including Lean files, build configuration and verification scripts, is distributed under the [MIT License](LICENSE).
* The article, README files, illustration, claim map, prior-work review and accompanying explanatory text are © 2026 QingCaiA under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). For reuse, credit *A universal vertex at equality for rainbow graphs with prescribed colour counts*, QingCaiA, [source](https://github.com/QingCaiA/rainbow-cone-obstruction), with OpenAI Codex assistance. Include the licence link and indicate changes.

## Pinned source code

This release contains the following earlier MIT-licensed sources from the same author account. Their MIT notice is retained. The text of earlier articles is linked for context.

1. [rainbow-triangle-trees, 154a10f63f0315b2ee85d79184d6afc6b8335e7e](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e/Rainbow) supplies all 67 of its `Rainbow/*.lean` modules unchanged. This includes the earlier book library, the extremal lower bounds used in the completion argument and the recursive definition and small models of 2-trees. See the [upstream notice](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/NOTICE.md).
2. [rainbow-quota-separations, 6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae/Rainbow) provides nine unchanged modules. They are BranchedBooks, Branches, Criteria, DeepBook, LinearLower, Ordered, PaintRows, RowShares and Unequal. This version also supplies the toolchain, manifest, Lake configuration, Git attributes and ignore rules, MIT licence, `verify.py` and `Replay.lean`. The audit command is retained with a new inventory. See its [notice](https://github.com/QingCaiA/rainbow-quota-separations/blob/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae/NOTICE.md).

The ten added modules are Nested, Saturation, Forcing, Obstruction, Five, Completion, Minimum, Trees, Bridge and OneLink. Nested adapts row accounting from RowShares and PaintRows. Forcing and Five adapt colour transport and acyclicity arguments from Ordered. Minimum and Trees reuse the subgraph, isomorphism and threshold proof patterns of SmallTrees and Results. OneLink specializes the branched-book result and adapts the power comparison from the earlier Gap module. The [claim map](CLAIMS.md) gives the precise division between inputs and new results.

## External software

Lean 4.19.0 and the nine package checkouts in [lake-manifest.json](lake-manifest.json) are external. Their source, build trees and caches are excluded. Keep their upstream licences when obtaining or redistributing them. Mathlib, batteries, aesop, Qq, plausible, importGraph, proofwidgets and LeanSearchClient use Apache-2.0, and Cli uses MIT. See the [pinned mathlib licence](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE). No code from the separate Google DeepMind formalization is included.
