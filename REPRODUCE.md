# Reproducing the proof

Start with the repository at version v1.0.0 or the extracted source tree. Use Bash, Git, Python 3 and Lean 4.33.1 with Lake and leanchecker. The article builds with pdfLaTeX. The code and the article are independent of each other.

1. At the repository root check the release files with `sha256sum -c SHA256SUMS`.
2. In a fresh checkout prepare the dependencies pinned by `lean/lake-manifest.json`. For a networked Lake installation the usual command is `(cd lean && lake exe cache get)`. Alternatively provide the nine exact Git checkouts with their built Lean libraries under `lean/.lake/packages`. Use only those nine packages. The recorded run used this second method. Check that `lean/.lake/build` does not contain any previously compiled project module.
3. Run the following commands at the repository root. The comparison is for the recorded toolchain, platform and output format. Investigate any differences in declaration types or axioms before relying on a run from a different environment.

```bash
set -euo pipefail
bash verify.sh > replay.log
cmp replay.log evidence/build.log
grep '^replaying ' replay.log
grep -E "^'Solid\.(result|growth)' " replay.log
```

The script checks dependency commit IDs and tracked modifications. It uses existing dependency caches, so a matching commit ID alone does not authenticate cached binary files. It compiles the eight project modules one at a time, prints the types and axiom dependencies of 63 declarations and replays every project module with Lean's kernel. Inspect the log as well as the exit status. Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. No external computational certificate is assumed.

To build the article in a separate directory, copy `tournament.tex` there and run `pdflatex -no-shell-escape -halt-on-error tournament.tex` twice. The layout and text can be compared with the supplied PDF. Build timestamps may change the PDF bytes.

## From the article to Lean

The declarations below are in the namespace `Solid`. The two bounds in the theorem are those in the supplied article.

| Paper | Lean declarations in namespace Solid | Domain or bridge |
|---|---|---|
| Section 1 | Tournament, Walk, d, dSet, Resolves | A loopless exclusive orientation. Walk starts at the landmark. Every length is a natural number, and the empty infimum is infinity. The infimum over the subtype includes the distinguished vertex when it belongs to X. |
| (1) | d_walk, d_tri, resolves_iff | Finite minima attained, concatenation and both directions of the strict criterion. The same S serves every comparison. |
| Minima | beta_attained, m_attained, m_le_order | The full set works and the transitive orientation exists. Fin n labels all n-element tournaments up to relabeling. A bijection and its inverse transport every arc, hence every walk of each length, all subsets and cardinalities. |
| Lemma 2 | common_target, reaches_bound, bound_of_nontrivial | The common target is chosen by induction. Induced reachability is closure under landmark steps. The visited set bounds full distances. Nontriviality follows from n ≥ 3. The separate singleton example documents why this premise matters. |
| Lemma 3 | degree_two, prefix_count, count | Full outdegrees, whole tie classes, shifted minima, sum and three possible offsets. No division by the number of outside vertices. |
| End of Section 2 | square_bound, capacity_arith, capacity, log_lower | The empty outside set is separate. The square inequality uses k ≥ 3 only in the other case. |
| Section 3 | Upper.arc_tournament, Upper.witness, Upper.realize, upper | A word injection, a common triangle and two landmarks per bit. All witnesses are in the final tournament. |
| Theorem 1 | ceil_capacity, log_upper, original, result, growth | Ceiling in the naturals, base-two real logarithm, small orders included. No external certificates. |

