# 3D Quadratic-Gradient Semilinear Elliptic Calderón: `O((log(1/δ))⁻²)` Logarithmic Stability (Lean 4.36.0)

Standalone, axiom-clean, 13-module Lean 4.36.0 + Mathlib formalization of quantitative logarithmic `L²(Q)` stability for the 3D quadratic-gradient semilinear elliptic inverse boundary value problem
```text
-Δ u + ⟨A(x) ∇u, ∇u⟩ + q(x) u² = 0   in Q = (0, π)³,   u|_{∂Q} = v|_{∂Q},
```
simultaneously recovering all six entries of the symmetric `3 × 3` matrix `A(x)` and the scalar potential `q(x)` (no ellipticity assumed on `A`):

1. **`quadratic_gradient_calderon_log_stability_3d` (Theorem Q)**: For any `0 < a < π / 2`, `M > 0`, and small-data sizes `ρ₀, r₀ > 0`, there exist `C > 0` (`C = 144 κ² √(1 + 4 M²)` with `κ = 78 π + 1/2`) and `0 < δ₀ < 1` such that for all `C²` admissible pairs `(A₁, q₁), (A₂, q₂) ∈ 𝒞(a, M)` supported in `[a, π - a]³` and all `0 < δ ≤ δ₀`, boundary Neumann proximity `‖∂_ν(u₁ - u₂)‖_{L²(∂Q)} ≤ δ` on small harmonic data implies `‖A₁ - A₂‖_{L²(Q)} + ‖q₁ - q₂‖_{L²(Q)} ≤ C (log(1/δ))⁻²`.
2. **`quadratic_gradient_small_data_solvability_3d` (Proposition F)**: Small-data forward solvability — there exists `ρ₁ > 0` such that every `(A, q) ∈ 𝒞(a, M)` and every entire harmonic `v` with `‖v‖_{C³(Q̄)} ≤ ρ₁` admits a `C²(Q̄)` solution `u` with `‖u - v‖_X ≤ r₀`.
3. **`quadratic_gradient_class_nonvacuity_witness_3d`**: Explicit non-vacuity witness in `𝒞(a, M)` with both `q ≠ 0` and `A 0 0 ≠ 0`.

> **Scope notes:** Coefficients are `C²` supported in `[a, π - a]³` with `‖Δ f‖_{L²} ≤ M`; Dirichlet data are restrictions of entire harmonic `v` measured in `C³(Q̄)`; `QGDataClose` quantifies over all pairs of small `C²(Q̄)` solutions in the weighted Wiener-sine `r₀`-ball (small-data existence is certified by Theorem 2; small-solution uniqueness `QuadGradUnique3D` and distinct-pair `QGDataClose` non-vacuity `QuadGradWitness3D` are formalized in follow-up modules outside this 13-module snapshot); in `Palomar/Challenge.lean`, `C > 0` and `0 < δ₀ < 1` are existentially quantified uniformly over `𝒞(a, M)` (with explicit proof witness `C = 144 κ² √(1 + 4 M²)` in `QuadGradAssembly3D`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
