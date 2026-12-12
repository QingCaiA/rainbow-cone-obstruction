# A universal vertex at equality for rainbow graphs with prescribed colour counts

[中文成果说明](README.zh-CN.md) · [Research note](PAPER.md) · [Claim map](CLAIMS.md) · [Prior work](PRIORITY.md) · [Lean log](verification/check.txt)

**Subdivide one edge of $K_4$ once.** Among graphs of degeneracy exactly two with at most five vertices, this is the unique isomorphism type whose rainbow-avoidance threshold is $O(k)$. It has linear order and admits `OrderedSplit`. Within 2-trees, the first linear example occurs at six vertices.

![The five-vertex exception, a path square and the one-edge separation](examples.svg)

The dark vertices form the retained right side. Each list gives a valid order for deleting the left side. In the final panel the same list works with or without the dashed edge.

## Statements

For fixed $H$ and positive $k$, $g(H,k)$ is the least $N$ such that for every $n\ge N$ and every vector of $k$ labelled nonnegative integers summing to $\binom n2$, some edge colouring of $K_n$ realizes exactly those counts and avoids a rainbow copy of $H$. Copies may be non-induced. All target edges must have pairwise different colours. If no such $N$ exists the threshold is infinite. This is [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606v1#page=2).

| Result | Formal entry points |
|---|---|
| For every $n\ge2k$ and every quota vector, one realization ensures that all rainbow graphs on $m\ge2$ vertices have at most $2m-3$ edges. Equality forces a universal vertex. | [simultaneous](Rainbow/Forcing.lean#L70), [saturation](Rainbow/Saturation.lean#L121) |
| A forbidden graph containing any subgraph at that edge count with no universal vertex has $g(H,k)\le2k$ and linear order. | [obstruction](Rainbow/Obstruction.lean#L13) |
| The five-vertex exception and the linear-growth equivalence through order five | [Five](Rainbow/Five.lean), [completion](Rainbow/Completion.lean#L129), [minimum](Rainbow/Minimum.lean#L90) |
| Every fixed 2-tree with no universal vertex has linear order. In particular this holds for every square of a path on at least six vertices. | [tree_linear, tree_small, path_linear and six](Rainbow/Trees.lean) |
| In a book with $t\ge3$ pages attach a leaf to one page. Joining that same leaf to a second page changes order $k^{4/3}$ to order $k$. The largest book still has $t$ pages. | [Bridge](Rainbow/Bridge.lean), [peak, middle and fixed_gap](Rainbow/OneLink.lean) |

[Earlier work](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae) used two induced forests $L,R$. For each nonempty $T\subseteq L$, the same vertex of $T$ must have at most one neighbour in $T$ and at most two in $T\cup R$. Failure of this condition suffices for linear growth. The converse fails even on the small examples above.

The [general question for degeneracy two](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) remains open. We make no assumption on the number of possible growth rates. We do not classify arbitrary 2-trees having a universal vertex.

## Reproduction

The pinned toolchain is Lean 4.19.0, commit `6caaee842e94`. Use Git, Python 3.10 or later and the nine checkouts and compiled dependency files pinned by [lake-manifest.json](lake-manifest.json). With elan installed, run from this repository in a fresh checkout.

```sh
lake exe cache get
python verify.py
python sanity.py
```

When the pinned packages already exist in a compatible cache, the dependency retrieval step can be omitted. Run `python verify.py --packages PATH_TO_PACKAGES` with the directory containing `mathlib` and the other eight checkouts. Use the pinned Lean binary on `PATH`. The verifier invokes Lean directly with one worker and a fresh temporary project output directory. It checks dependency revisions and tracked changes. It uses the dependency build files but excludes any previous project objects. The verifier never writes to those package directories. Use `--record` to regenerate [verification/check.txt](verification/check.txt) after a successful run.

* [Audit.lean](Audit.lean) prints central definitions and every explicitly named public theorem and lemma with its transitive axioms. A separate aggregate pass includes private and generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are accepted.
* [Replay.lean](Replay.lean) reconstructs an environment from external imports alone and resubmits all project declarations to Lean's kernel. It rejects project axioms, unsafe or partial declarations, and inconsistent duplicates. This is another pass through the same Lean kernel. It relies on the pinned external environment.
* [sanity.py](sanity.py) independently checks small graph embeddings, deletion orders and sample quota allocations. Its [output](verification/sanity.txt) plays no role in Lean verification.

The release log covers **87 modules, 384 named public theorems and lemmas, and 1,614 distinct declarations** including 1,324 theorem declarations. One identically repeated equation theorem is compared and replayed once. The log ends with SHA-256 hashes of the verification inputs.

## Credit

QingCaiA, 13 December 2026. OpenAI Codex assisted with mathematical arguments, implementation, verification and writing. See [licences and reused sources](NOTICE.md). Code is MIT, the article and documentation are CC BY 4.0. No claim of peer review, worldwide priority or first formalization is made.
