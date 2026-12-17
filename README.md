# LeanProofs

Lean 4 formalizations (using Mathlib) and accompanying human-readable LaTeX proofs.

## Contents

* **`LeanProofs/CompanionKappaBound.lean`** — Formalizes inverse-norm bounds for balanced companion realizations (`companion_inv_norm_bound` and `companion_inv_norm_bound_deg1`).
* **`paper/`** — Human-readable LaTeX write-ups (`main.tex`, `companion_kappa_bound.tex`).

## Building

### Lean proofs
```bash
lake exe cache get
lake build
```

### LaTeX paper
```bash
cd paper
latexmk -pdf main.tex
```

## License

Released under the [Apache License 2.0](LICENSE).
