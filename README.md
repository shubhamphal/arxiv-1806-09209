# The Automorphism Group of the Substructure Ordering of Finite Directed Graphs (`arXiv:1806.09209`)

This repository contains a self-contained, computer-free Lean 4 formalization (`Arxiv180609209.lean`, 9,115 lines) and companion AMS LaTeX paper (`paper/arxiv_1806_09209.tex`, `paper/arxiv_1806_09209.pdf`, 20 pages) affirmatively resolving **Conjecture 4** of Ádám Kunos (*Order* **38** (2021), no. 3, 401--420, [doi:10.1007/s11083-020-09548-x](https://doi.org/10.1007/s11083-020-09548-x), [arXiv:1806.09209](https://arxiv.org/abs/1806.09209)), subsequently studied and restated as open in **Conjecture 2.1** of Fanni K. Nedényi and Ádám Kunos (*Order* **41** (2024), no. 2, 485--496, [doi:10.1007/s11083-023-09642-w](https://doi.org/10.1007/s11083-023-09642-w), [arXiv:2209.05820](https://arxiv.org/abs/2209.05820)).

## Main Results

Let `D` be the type of isomorphism classes of finite nonempty directed graphs (with loops allowed), ordered by the induced-substructure relation `SubLE`, and let `N = (Fin 4 → Multiplicative (ZMod 2)) × Equiv.Perm (Fin 4)` equipped with Kunos's involutive semidirect-product action `alpha : Multiplicative (ZMod 2) →* MulAut N` sending `1` to `(p, q, r, s, π) ↦ (q, p, s, r, (BC) π (BC))`. We prove:

- `Arxiv180609209.aut_eq_id_of_fixes_le_three` (line 9068, Theorem 1.3): every order automorphism `φ : SubLE ≃r SubLE` fixing all `x : D` with `vertexCount x ≤ 3` is the identity (lowering the 12-level threshold of Nedényi and Kunos to the sharp value `3`).
- `Arxiv180609209.arxiv_1806_09209` (line 9075, Theorem 1.1): `Nonempty ((SubLE ≃r SubLE) ≃* (N ⋊[alpha] Multiplicative (ZMod 2)))`.
- `Arxiv180609209.card_aut_subLE` (line 9088, Corollary 1.2): `Nat.card (SubLE ≃r SubLE) = 768`.

All results are proved over six fine-grained `mathlib` imports with zero `sorry`, zero computational decision tactics (`decide` / `native_decide`), zero heartbeat overrides, and depend strictly on the standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

## Repository Layout

- `Arxiv180609209.lean` — single-module Lean 4 formalization.
- `Challenge.lean`, `Solution.lean`, `comparator.json` — pure-Mathlib challenge specification and `comparator` configuration.
- `paper/arxiv_1806_09209.tex`, `paper/arxiv_1806_09209.pdf` — self-contained 20-page `amsart` manuscript.
- `formalization.yaml` — Palomar schema v0.4 metadata and declaration alignment.

## Building and Verification

Requires `leanprover/lean4:v4.35.0-rc2` and `mathlib4` at `v4.35.0-rc2`:

```bash
lake exe cache get
lake build
```

## Authors and License

- Shubham Milind Phal
- Gemini (Google DeepMind)

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
