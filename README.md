# Uniform Average Mixing on Cartesian Products of Complete and Complete Bipartite Graphs

Bilingual research manuscript and Lean 4 reproducibility package. The two vector figures show the six elementary graph factors and example product obstructions. This is a research contribution, not a peer-reviewed journal publication.

## Problem and result

For the continuous-time quantum walk of a weighted Cartesian-sum adjacency matrix, does there exist one finite probability law of strictly positive observation times such that **every** averaged transition probability equals the reciprocal of the product vertex count? The same time is shared by all factors and all starting vertices.

The answer is classified here for (1) arbitrary unweighted Cartesian products of nontrivial complete and complete bipartite graphs and (2) all two-factor products from those families with arbitrary positive direction weights. In both cases excluded individual factors are proved separately.

Let E=K2, T=K3, P=P3, Q=K4 or C4, S=K1,3. For unweighted products the necessary and sufficient condition is: at most one P, and at most one of the three conditions "at least one Q or at least two E", "at least two T", "at least one S" is true. In particular, every pair in E,E,T,T is feasible, but the full product is not.

For weighted pairs use the natural frequencies (edge weight multiplied by 2, 3, sqrt(2), 4, sqrt(3) respectively); the full ratio and divisibility table is in Section 4 of both manuscripts. These are infinite-parameter classification theorems, not a finite census of graph sizes or weights.

## Manuscripts and verification

- [English PDF](papers/product-core-en.pdf) · [LaTeX](papers/product-core-en.tex)
- [中文论文](papers/product-core-zh.pdf) · [LaTeX](papers/product-core-zh.tex)
- [WeightedFinal.lean](lean/WeightedFinal.lean): `ProductResonance.weighted_elementary_pair_iff`
- [FinalClassification.lean](lean/FinalClassification.lean): `ProductResonance.elementary_cartesian_iff`
- [VERIFICATION.md](VERIFICATION.md) · [REFERENCES.md](REFERENCES.md) · [RIGHTS.md](RIGHTS.md)

The formalized statements are for actual matrix exponential dynamics and finite positive-time laws. The analytic manuscript additionally supplies the arbitrary Borel-law impossibility argument and the twelve-time unweighted compression bound; these latter assertions are not separately kernel formalized. No claim is made about arbitrary graph families or arbitrary independently weighted products of more than two factors.

## Reproduce

Linux, bash, git, curl, tar with zstd, Python 3 and network access to the pinned Lean/Mathlib upstreams are required.

```sh
bash scripts/verify.sh
```

The script downloads the pinned Lean 4.36.0 toolchain and Mathlib dependencies, compiles all 49 project modules in a **fresh** directory, runs the official leanchecker for each, checks 154 explicit standard-only axiom reports and executes exact rational certificate and table checks. It does not reuse project oleans. The independent standalone clean CI at run 52325847312 also passed. The previously verified local log is [artifacts/fresh-local-49.log](artifacts/fresh-local-49.log). The script caches only dependencies.

OpenAI ChatGPT (including Dot) and Codex substantially assisted mathematical exploration, proof, literature review, exact computation, formalization, verification and writing. The manuscripts are anonymous; repository account identity is not an author byline.

To regenerate the original vector illustrations, run `python3 scripts/draw_figures.py` with Matplotlib installed.
