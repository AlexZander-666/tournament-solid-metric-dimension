# Rights and sources

## Original software

Copyright 2026 Bowen Zuo and Xiaojuan Luo.

The authors license their original Lean files, project configuration and verification scripts under the [Apache License, Version 2.0](LICENSE). This covers the implementation in `lean/*.lean`, `lean/lakefile.toml`, `audit_types.py` and `verify.sh`. The toolchain descriptor and dependency manifest identify the versions used. No dependency source tree, third-party binary or compiled proof object is distributed here.

## Paper, documentation and records

Copyright 2026 Bowen Zuo and Xiaojuan Luo. The authors provide the article (`tournament.tex` and `tournament.pdf`) for public reading, download and local compilation. They reserve other rights in the paper. No open-content licence is granted for the article, accompanying prose or verification records. Readers may use the supplied instructions and records to check the results. The software licence applies only to the software identified above. Nothing here limits rights available under applicable law or the hosting platform's terms.

## Material credited to others

- Anni Hakanen and Pavan P D, [Solid-Resolving Sets on Directed Graphs, v1](https://arxiv.org/abs/2610.35041v1), 26 October 2026. Definition 1.1, Theorems 2.1 and 2.4, and the discussion following Conjecture 3.4 are the source of the definition, criteria and question. The arXiv record identifies the [non-exclusive distribution licence](https://arxiv.org/licenses/nonexclusive-distrib/1.0/). Only a citation is supplied here.
- TrureTuring contributors, [issue 22881](https://github.com/the-omega-institute/trureturing/issues/22881) and [pull request 25614](https://github.com/the-omega-institute/trureturing/pull/25614), merged [3 November 2026](https://github.com/the-omega-institute/trureturing/commit/4b562df32aa6883c210fc87aae173a1c481c19d1). The [repository licence at that revision](https://github.com/the-omega-institute/trureturing/blob/4b562df32aa6883c210fc87aae173a1c481c19d1/LICENSE) is Apache-2.0. The discussion of distance profiles, antichains and a terminal triangle is prior work. No issue text, proof files or programs from that repository are distributed here.
- [Lean](https://github.com/leanprover/lean4/tree/v4.33.1), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and the other [locked packages](lean/lake-manifest.json) have their own authors and licence terms. The runtime and library code remain separate from this distribution. All references to outside work identify its source and do not grant rights on anyone else's behalf.
