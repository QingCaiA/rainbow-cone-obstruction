# A universal vertex at equality for rainbow graphs with prescribed colour counts

QingCaiA · 13 December 2026 · Research note with OpenAI Codex assistance

[Formal statements](CLAIMS.md) · [Prior work](PRIORITY.md) · [Reproduction](README.md#reproduction) · [中文](README.zh-CN.md)

## Abstract

For $n\ge 2k$ we realize any $k$ prescribed colour counts on $K_n$ so that **every** rainbow graph on $m\ge2$ vertices has at most $2m-3$ edges and equality forces a universal vertex. This gives a linear threshold for every 2-tree with no universal vertex. For graphs of degeneracy two on at most five vertices, linear growth occurs exactly for $K_4$ with one edge subdivided once. That graph admits the strengthened ordered forest partition from earlier work. Within 2-trees the first linear example has six vertices. We also specify a single edge whose addition lowers the threshold of an infinite family from order $k^{4/3}$ to order $k$ while preserving the largest book and the ordered partition property. The proof pairs complementary monochromatic stars before sorting the cross-edge allocations.

## 1. Setting and provenance

Let $H$ be a finite simple graph and $k\ge1$. For every $n\ge N$ and every vector $(w_i)_{i\in[k]}$ of nonnegative integers with $\sum_i w_i=\binom n2$, require the existence of a colouring of $E(K_n)$ with exactly $w_i$ edges of colour $i$ and no rainbow copy of $H$. The minimum such $N$ is $g(H,k)$, with value infinity when there is no such $N$. The colours are labelled. A copy uses distinct vertices, may omit host edges, and must have mutually distinct colours on **all** of its edges. The realizing colouring may vary with the vector.

See [Wu and Yan, Definition 1.3, Question 1.5 and Theorem 1.9](https://arxiv.org/pdf/2309.05606v1#page=2). The [May 2023 Warwick talk, slide 31](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) asks for the orders for all graphs of degeneracy two. This paper settles subcases. All order statements concern fixed targets as $k$ tends to infinity.

An [earlier construction](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae) forces every rainbow copy to admit a partition into induced forests $L,R$ with the following property. For every nonempty $T\subseteq L$ some $x\in T$ satisfies simultaneously

$$
d_T(x)\le1,\qquad d_{T\cup R}(x)\le2.
$$

This property is `OrderedSplit`. Its failure suffices for linear growth. Does linear growth force failure? The question concerns that subsequent criterion. We do not attribute it to Wu and Yan.

The earlier general lower bound used below is [`Graph.linear_lower`](Rainbow/LinearLower.lean). For each fixed loopless target some positive integer $D$ works for all sufficiently large $k$ and every admissible starting order $N$, giving $k\le DN$. We keep the quantifier over all $N$ in lower bounds, so the argument also handles a missing finite threshold. When a matching upper bound is available, the formal conclusion explicitly selects a least $N$.

## 2. Pairing stars to get nested sets

**Lemma 1.** Let $n=k+b$ with $b\ge k\ge1$. Use a left clique indexed by $0,\ldots,k-1$ and a right clique indexed by $0,\ldots,b-1$. Each internal edge takes the label at its earlier endpoint. One can realize every prescribed vector so that row $i$ uses its own internal label $p_i$ on all crossing edges except the first $d_i$ columns, where it uses $s_i$, with $d_0\le\cdots\le d_{k-1}$. The two labels may coincide.

**Proof.** The internal star of an index consists of its edges to later indices in the same clique. Pair the star of left index $i$ with the star of right index $b-1-i$. Give these two stars the same primary label. Their combined size is $(k-1-i)+i=k-1$. Adding the $b$ crossing edges from the left index makes every paired row cost the same amount $q=k-1+b$.

First pay for all unpaired right stars. At each step their remaining total cost plus $kq$ is still available. Some colour has enough remaining for the next whole star, since its size is at most $b-1$ and the average available is at least $q$. This is the specialization of [`Book.pay`](Rainbow/Payments.lean) used in [`Nested.allocate`](Rainbow/Nested.lean).

The remaining total is $kq$. Apply [`Unequal.assign`](Rainbow/RowShares.lean) with all internal sizes equal to $k-1$. There are at most $k$ positive quotas. The allocation gives two labels per row and a second share $d_i\le b$. Thus all internal positions can receive the primary label. In the equal-width case the allocation can be understood by taking a positive quota below $q$ and filling the balance from a quota at least $q$, or spending a whole row in one colour if none is short. One keeps at most as many active quotas as remaining rows. The smaller of the two shares fits in $b$ positions because $q\le2b$.

**Now permute the allocations**, keeping each triple $(p_i,s_i,d_i)$ intact, into nondecreasing order of $d_i$. The paired costs are constant, so the permutation preserves each colour total. Put the second shares on the initial segments of the right clique. The formal proof reindexes finite sums, checks each colour separately and transports the colouring to `Fin n`. See [Nested.lean](Rainbow/Nested.lean). ∎

## 3. A universal vertex in the equality case

Put the left indices before the right indices. For a left vertex mark precisely its initial segment of right indices from Lemma 1. For a right vertex mark the entire right clique. These sets increase by inclusion as the rank increases. Restrict ranks and marks along a rainbow copy.

For any two distinct neighbours of a vertex $x$ at least as late as $x$, exactly one is marked by $x$, and no vertex marks $x$. Indeed, a right vertex has only one colour to later vertices. A left vertex has at most two, one on its marked set and one elsewhere. Distinct neighbours in a rainbow copy require distinct colours. This restriction is [`Pattern`](Rainbow/Saturation.lean). The formal predicate allows ties in rank and tests each pair with both ranks at least that of $x$. Its nestedness applies to all marks. It is preserved under deletion of edges and vertices by [`Pattern.restrict`](Rainbow/Obstruction.lean).

**Lemma 2.** A simple graph with this pattern has at most $2m-3$ edges on each $m$-vertex set for $m\ge2$. At equality there is a vertex adjacent to every other vertex in the set.

**Proof.** Remove a vertex $x$ of minimum rank. At most two neighbours remain, since three cannot be pairwise different with respect to membership in a single marked set. Starting from the one-edge bound on two vertices gives the asserted bound. At equality with $m\ge3$, $x$ has two remaining neighbours and the remainder $T$ attains equality too.

For the equality case we maintain a stronger statement on every saturated set $S$ of size at least three. It has a universal vertex $u$ such that **any** vertex of rank at most the minimum rank of $S$ can mark only $u$ within $S$. The marking vertex may lie outside $S$.

Let $u$ be the uniquely marked neighbour of $x$ in $T$. If $|T|=2$, its two vertices are adjacent and both are neighbours of $x$, so the only marked vertex of $T$ for $x$ is $u$. Otherwise the inductive statement for $T$, applied to the marking vertex $x$, identifies $u$ with its universal vertex. In both cases $u$ is universal on $S$. No vertex marks $x$, since $x$ has two remaining neighbours. Every vertex of rank at most that of $x$ marks a subset of what $x$ marks. Thus it can mark only $u$ within $S$, closing the induction. For $m=2$ at equality either endpoint is universal. See [`suffix` and `saturation`](Rainbow/Saturation.lean). ∎

**Theorem 3.** For every $k\ge1$, $n\ge2k$ and prescribed vector there is a realization in which Lemma 2 holds for every rainbow subgraph. In particular if a fixed graph $H$ contains any subgraph on $m\ge2$ vertices with at least $2m-3$ edges and no universal vertex, then

$$
g(H,k)\le2k,\qquad g(H,k)=\Theta_H(k).
$$

The first inequality holds for every positive $k$. The lower comparison in the order statement is eventual.

**Proof.** Combine Lemma 1, the rank and mark construction and Lemma 2. The realization in [`simultaneous`](Rainbow/Forcing.lean) precedes the choice of target. The offending subgraph may omit edges even between the selected vertices. Use the pattern on that subgraph, then apply the general linear lower bound. The formal [obstruction theorem](Rainbow/Obstruction.lean) uses twice the edge count to avoid division. ∎

## 4. A unique first exception

**Theorem 4.** Among simple graphs of degeneracy exactly two on at most five vertices, the following are equivalent.

1. The threshold has an eventual linear upper bound.
2. The threshold has linear order.
3. The graph is isomorphic to $D$, the once-subdivided $K_4$ obtained by replacing edge $12$ on vertices $1,2,3,4$ with $10,02$.

Moreover $D$ is connected and admits `OrderedSplit`.

![The five-vertex exception, the first path-square example, and the new edge in Section 6](examples.svg)

**Proof.** The seven edges of $D$ attain the count of Lemma 2 without a universal vertex. For the ordered split retain $1,3$ on the right and delete $0,2,4$ from the left in that order. The [finite checks](Rainbow/Five.lean) also verify simplicity, connectedness and both parts of the degeneracy definition.

We claim that every remaining graph in the stated range embeds in the three-page book or the gem $P_5^2$. An independent set of at most three vertices whose complement has size at most two gives a book embedding, with the independent vertices as pages. For at most three vertices one can take a single page. At order four take a nonadjacent pair, available because every nonempty vertex set has a vertex of degree at most two within it.

At order five choose $x$ of degree at most two and let $T$ be the other four vertices. There is a missing edge $ab$ within $T$. If any such pair has an endpoint missed by $x$, name it $a$. If $xb$ is missing too, $x,a,b$ form the required independent triple. Otherwise choose another nonneighbour $c$ of $x$ within $T$, distinct from $a,b$. The missing edges $ba,ax,xc$ form a four-vertex path. The order $a,c,d,b,x$, where $d$ is the remaining vertex, embeds the graph in the gem. Indeed, the three pairs at distance greater than two in that order are all missing.

In the remaining case both endpoints of every missing edge of $T$ are neighbours of $x$. Since there is at least one missing edge and $x$ has degree at most two, its neighbours are exactly $a,b$ and $ab$ is the only missing edge of $T$. This gives $D$. The argument is formalized in [Completion.lean](Rainbow/Completion.lean) for arbitrary finite labels.

For either embedding, any starting order that works for the smaller graph also works for the containing graph. By the earlier matching orders for the [three-page book](Rainbow/BookUpper.lean) and the [gem](Rainbow/Results.lean), one positive constant $L$ works for both types and every subgraph, giving $N>k^{4/3}/L$ for any admissible $N$ for all sufficiently large $k$. [`past`](Rainbow/Minimum.lean) proves this eventually exceeds $Mk$ for each fixed real $M$. This excludes every linear upper bound. The [equivalence](Rainbow/Minimum.lean) follows, without assuming a list of possible growth orders. ∎

## 5. The first linear 2-tree

**Theorem 5.** Every fixed 2-tree with no universal vertex has linear order. In particular $g(P_m^2,k)=\Theta_m(k)$ for every fixed $m\ge6$. The minimum size of a 2-tree of linear order is six, even if `OrderedSplit` is required.

**Proof.** The recursive definition begins with an edge and adds each vertex on an existing edge. Each addition contributes exactly two edges, giving equality in the count of Lemma 2. Apply Theorem 3. For the square of a path on vertices $0,\ldots,m-1$, the earlier [2-tree certificate](Rainbow/SmallTrees.lean) applies. A universal vertex would have to lie within distance two of both indices $0$ and $5$.

At six vertices take right vertices $2,3$ and delete $0,5,1,4$ in that order. The [formal certificate](Rainbow/Trees.lean) allows tied ranks for the two ends and for their successors. For at most five vertices, the earlier complete list consists of books with zero through three pages and the gem. Each embeds in the three-page book or the gem. Apply the lower comparison of Section 4, including the case that no finite threshold exists. ∎

## 6. One fixed edge, at every sufficiently large colour count

**Theorem 6.** Take a $t$-page book with spine $34$ and pages $1,2,5,\ldots,t+2$. Add a new vertex $0$ adjacent just to $1$ to obtain $A_t$. Set $B_t=A_t+02$. For $t\ge2$ both are connected, of degeneracy two, and admit `OrderedSplit`. They have the same $t+3$ vertices and the same maximum book size $t$, with the same induced book. For each fixed $t\ge3$,

$$
g(A_t,k)=\Theta_t(k^{4/3}),\qquad g(B_t,k)=\Theta_t(k).
$$

There is an integer $C_t>0$ such that for all sufficiently large $k$,

$$
k\,g(B_t,k)^3<C_t\,g(A_t,k)^3.
$$

**Proof.** Retain $1,3$ and give $0$ and the pages indexed at least $5$ the first deletion rank, then $2$, then $4$. This works before and after the change. Removing $0$ leaves the same book. The endpoints of $34$ have exactly $t$ common neighbours. For an edge incident with $0$ all common neighbours lie among $1,2$. On any other edge except the spine they lie among $3,4$. See the [structural proofs](Rainbow/Bridge.lean) and [book bound](Rainbow/OneLink.lean).

The induced graph of $B_t$ on $0,\ldots,4$ is $D$, so the linear conclusion for $B_t$ already holds for $t\ge2$. For $A_t$ use the inherited [branched-book theorem](Rainbow/BranchedBooks.lean) with one leaf, which gives the matching order for $t\ge3$. Write $A,B$ for the two least thresholds. Eventually $A>k^{4/3}/L$ with $L$ a positive integer and $B\le2k$. Cubing gives $kB^3\le8k^4<(2L)^3A^3$, as checked in [`fixed_gap`](Rainbow/OneLink.lean). ∎

This comparison fixes the edge independently of $k$. The earlier [four-step result](https://github.com/QingCaiA/rainbow-quota-separations/blob/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae/Rainbow/OneEdge.lean) on different targets only selected one fixed step on an unbounded subsequence. We leave the order of $A_2$ unspecified here. Neither the equality argument nor these examples settle all targets with a universal vertex or imply a full list of possible exponents.

## Verification and credit

See the [statement index](CLAIMS.md), [audit and replay](verification/check.txt), [priority review](PRIORITY.md) and [licences and provenance](NOTICE.md). The external experiments are optional. Their answers are never read by Lean. The article has not undergone peer review.
