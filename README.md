# The minimum solid-metric dimension of tournaments grows logarithmically

**Version 1.0.0** · [Article](tournament.pdf) · [TeX](tournament.tex) · [Reproduction guide](REPRODUCE.md) · [Citation](CITATION.cff)

Bowen Zuo and Xiaojuan Luo (corresponding author, luoxj@ecust.edu.cn)  
East China University of Science and Technology

How few landmarks suffice in a tournament of a given order? The minimum grows logarithmically. This repository gives a construction at every order, an independent counting argument and a Lean verification of both sides of the bound.

## Two verified statements

Take all orientations of the complete graph on $n$ vertices, including tournaments that are not strongly connected. Measure directed distance from a landmark in the full tournament, with infinity for an unreachable vertex. A single set $S$ must work for every vertex $v$ and every nonempty set $X$ other than the singleton of $v$. The set $X$ may contain $v$. Some $s$ in $S$ must satisfy

$$
d(s,v)\ne\min_{x\in X}d(s,x).
$$

Write $m(n)$ for the minimum size of such a set over all tournaments of order $n$.

1. **Explicit bounds** (`solid-explicit`). For every integer $n\ge3$,

   $$\frac{\log_2 n}{\log_2 9}\le m(n)\le\min(n,2\lceil\log_2 n\rceil+3)\le4\log_2 n.$$

   [Source S](https://github.com/AlexZander-666/tournament-solid-metric-dimension/blob/7463717b31d55526ea8df31be8c2112646bc1e30/lean/Theorem.lean) proves `Solid.result : Solid.Claim`. [Build record V](https://github.com/AlexZander-666/tournament-solid-metric-dimension/blob/b443f8270904a9c9d0b0ccc4d81617838bbb5b6d/evidence/run.json) records its type contract and axiom dependencies.
2. **Uniform growth** (`solid-growth`). There exist real constants $0<c\le C$ such that every integer $n\ge3$ satisfies $c\log_2 n\le m(n)\le C\log_2 n$. The witnesses are $1/\log_2 9$ and $4$.

   [Source S](https://github.com/AlexZander-666/tournament-solid-metric-dimension/blob/7463717b31d55526ea8df31be8c2112646bc1e30/lean/Theorem.lean) proves `Solid.growth : Solid.Growth`. [Build record V](https://github.com/AlexZander-666/tournament-solid-metric-dimension/blob/b443f8270904a9c9d0b0ccc4d81617838bbb5b6d/evidence/run.json) records its type contract and axiom dependencies.

For the upper bound, use all vertices at small orders. Otherwise, pair two landmarks for each bit of a binary word and add a directed triangle. Every outside vertex receives an arc from the triangle's three vertices and from exactly one member of each pair. Distinct words give witnesses in both directions. The triangle supplies the witnesses from an outside vertex against a landmark. The lower bound in the article groups outside vertices by nested prefixes of full outdegree, including ties. The sum of coordinate minima identifies the vector of minima along this chain. Each coordinate then has just three possible offsets.

## A stronger lower bound from prior work

[Hakanen and Pavan, Theorems 2.1 and 2.4](https://arxiv.org/abs/2610.35041v1) already imply **$m(n)\ge\log_2 n$**. Here is the deduction for tournaments. If $x$ is outside a feasible landmark set, it is not forced. For each landmark $s$, Theorem 2.4 gives an in-neighbor $w$ of $x$ outside the closed in-neighborhood of $s$. Thus $s\to w\to x$. Every outside distance profile has entries in $\{1,2\}$.

By Theorem 2.1 two different outside vertices must have strictly smaller entries in opposite directions, hence differ in at least two coordinates. Deleting one fixed coordinate therefore keeps the profiles distinct. With $k=|S|\ge1$ this gives at most $2^{k-1}$ outside vertices, including the empty case. Since $k\le2^{k-1}$ even for $k=1$, we get $n\le k+2^{k-1}\le2^k$. This consequence of the published criteria lies outside the two Lean targets above. The article retains its weaker, self-contained counting bound.

[Issue 22881](https://github.com/the-omega-institute/trureturing/issues/22881) already discusses distance profiles, antichains and a terminal triangle. The [merged proof](https://github.com/the-omega-institute/trureturing/commit/4b562df32aa6883c210fc87aae173a1c481c19d1) gives order limits of 4, 6 and 10 for landmark counts of 3, 4 and 5 respectively. The contribution presented here is the simultaneous construction for arbitrary orders, the prefix count and their formalization. We make no priority claim and do not determine the exact spectrum.

## Verification and reuse

The review scope for this version covers the article, both statements above, their formal definitions and proofs, the source and evidence commits, and this announcement. [Build and axiom output](evidence/build.log) and [kernel replay](evidence/kernel.log) cover 63 declarations and eight modules. With the pinned dependencies prepared, run `bash verify.sh` in a fresh checkout. See the [guide](REPRODUCE.md) for prerequisites, scope and the article-to-code mapping. The [checksums](SHA256SUMS) cover every other tracked file.

The [software licence](LICENSE) is Apache-2.0 for the original code. The [rights and source notes](RIGHTS.md) describe the separate terms for the paper, documentation and third-party material.

Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo supervised the research direction. AI assisted with coding, proof drafting and verification. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
