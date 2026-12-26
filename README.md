# Material Strength Enforces Exact 3D Field and Energy Ceilings on Self-Contained Magnets from Fusion Coils to Magnetar Crusts

Lean 4.37.1 formalization of *Material Strength Enforces Exact 3D Field and Energy Ceilings on Self-Contained Magnets from Fusion Coils to Magnetar Crusts* by Dave Goel ([doi:10.5281/zenodo.25639121](https://doi.org/10.5281/zenodo.25639121); version 1: [doi:10.5281/zenodo.25639122](https://doi.org/10.5281/zenodo.25639122)), using theorem numbers from version 1.

## What is in this repository

- [`lean/`](lean/) — Lean 4.37.1 formalization proving **five compared headline core theorems** (Theorems 1(a), 2, Corollaries 1(a)–(b), and Theorem 4(a)) mirrored in `RegistryChallenge.lean` / `comparator.json`, together with **ten additional theorems** proved in the `MagnetStrength` library (Lemma 1, Theorems 1(b), 3, 4(b), 5, 6(a)–(b), and 7(a)–(c)), all using only Lean's three standard axioms, with zero `sorry` and zero custom axioms. The five compared theorems assume no step of the paper's proofs; in Theorem 4(a) (Eqs. 3.17–3.18), `B` is taken `C³` on the current-free open bore `B_R` rather than deriving smoothness from distributional `∇·B = 0, ∇×B = 0` via Weyl's lemma (Weyl 1940), and Corollary 1(a) assumes integrability of the weighted yield bounds on `Ωs`. Includes `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml`, and `CLAIM_MAP.tsv`. The guide in the [`lean` folder](lean/README.md) explains the exact scope and verification commands.
- [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE) — Apache License, Version 2.0.

## Quick check

```bash
cd lean
bash scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).
