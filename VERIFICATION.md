# Verification and scope

Lean v4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9); Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The manifest is in dependencies/.

49 modules, 5880 physical source lines, including three reused cycle modules (394 lines). The source list is MODULES.txt. The exact source was first built locally from a fresh project directory with no copied project objects, with 49 build stages, 49 official kernel checker replays, and 154 explicit standard-only axiom reports (propext, Classical.choice, Quot.sound). A separate clean GitHub Actions replay of these exact Lean files, run 52321547335, also succeeded. The standalone project CI (52325847312) independently passed the same ordered fresh build and kernel replay, together with the Python certificate checks. Later manuscript and illustration changes do not modify the frozen 49 Lean source files. Compiler linter warnings are not proof failures.

The primary theorem weighted_elementary_pair_iff covers all six elementary graph kinds and every pair of strictly positive natural rates, for actual weighted Cartesian-sum adjacency matrices. The unweighted theorem elementary_cartesian_iff covers arbitrary multiplicities of the six kinds. PhysicalSize and FactorMarginals establish individual-size exclusion and marginalization independently. The analytic proof extends the nonexistence statements to arbitrary Borel laws on real observation times and derives a twelve-time unweighted support bound, which are not separately Lean-formalized claims.

The independent rational verifier reads all eleven canonical Lean positive polynomial certificates, verifies Chebyshev/Bernstein polynomial equality, all nonnegative sparse weights, normalization and 76 joint cosine moments. The ratio-table audit checks 361548 oriented reduced rational comparisons through p,q<=128 and symmetry. These tests are supplementary to proofs for arbitrary ratios, not an enumeration proof.

No journal peer review or exhaustive originality guarantee is claimed.
