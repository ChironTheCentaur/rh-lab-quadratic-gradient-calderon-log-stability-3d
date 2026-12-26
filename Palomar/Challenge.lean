/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Set Real

namespace QuadGradCalderon3DChallenge

/-- Points of `ℝ³`, as functions `Fin 3 → ℝ`. -/
abbrev R3 := Fin 3 → ℝ

/-- The open cube `Q = (0, π)³`. -/
noncomputable def cubeQ : Set R3 := Set.pi univ fun _ => Ioo 0 π

/-- The closed cube `Q̄ = [0, π]³`. -/
noncomputable def cubeQc : Set R3 := Set.pi univ fun _ => Icc 0 π

/-- The interior cube `K = [a, π - a]³` carrying the coefficients. -/
noncomputable def cubeK (a : ℝ) : Set R3 := Set.pi univ fun _ => Icc a (π - a)

/-- Partial derivative `∂ᵢ f`. -/
noncomputable def pd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- Partial derivative `∂ᵢ f` within the closed cube `Q̄` (one-sided on the faces). -/
noncomputable def pdW (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  fderivWithin ℝ f cubeQc x (Pi.single i 1)

/-- Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
noncomputable def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pd i (pd i f) x

/-- Laplacian within the closed cube `Q̄`. -/
noncomputable def lapW (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pdW i (pdW i f) x

/-- One admissible coefficient entry: `C²`, supported in `K = [a, π - a]³`, `‖Δ f‖_{L²} ≤ M`. -/
def EntryOK (a M : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ tsupport f ⊆ cubeK a ∧ ∫ x, (lap f x) ^ 2 ≤ M ^ 2

/-- Admissible coefficient class `𝒞(a, M)`: symmetric `3 × 3` matrix `A(x)` and potential `q(x)`,
each entry in `EntryOK a M`. No ellipticity is assumed on `A`. -/
def QGClass (a M : ℝ) (A : Fin 3 → Fin 3 → R3 → ℝ) (q : R3 → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, EntryOK a M (A i j)) ∧ EntryOK a M q

/-- Quadratic-gradient + quadratic-potential nonlinearity `∑ᵢⱼ Aᵢⱼ ∂ᵢu ∂ⱼu + q u²`. -/
noncomputable def bForm (A : Fin 3 → Fin 3 → R3 → ℝ) (q u : R3 → ℝ) (x : R3) : ℝ :=
  (∑ i, ∑ j, A i j x * pdW i u x * pdW j u x) + q x * u x ^ 2

/-- Entire harmonic functions on `ℝ³` (Dirichlet boundary data are their restrictions to `∂Q`). -/
def IsEntireHarmonic (v : R3 → ℝ) : Prop := ContDiff ℝ 3 v ∧ ∀ x, lap v x = 0

/-- `‖v‖_{C³(Q̄)} ≤ ρ`. -/
def C3Le (v : R3 → ℝ) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 3, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ

/-- Sine coefficient of `w` on `Q = (0, π)³`. -/
noncomputable def sineCoeff (w : R3 → ℝ) (k : Fin 3 → ℤ) : ℝ :=
  (1 / π ^ 3) * ∫ x in cubeQ, w x * ∏ i, Real.sin (k i * x i)

/-- Euclidean length `|k|` of a lattice frequency `k ∈ ℤ³`. -/
noncomputable def kNorm (k : Fin 3 → ℤ) : ℝ := √(∑ i, ((k i : ℝ)) ^ 2)

/-- Weighted Wiener-sine norm bound `∑_k |k| |ŵ_k| ≤ r` (summable). -/
def XNormLe (w : R3 → ℝ) (r : ℝ) : Prop :=
  Summable (fun k => kNorm k * |sineCoeff w k|) ∧ ∑' k, kNorm k * |sineCoeff w k| ≤ r

/-- `u` is a small `C²(Q̄)` solution of `-Δ u + ⟨A ∇u, ∇u⟩ + q u² = 0` in `Q` with `u = v` on `∂Q`
and `‖u - v‖_X ≤ r₀`. -/
def IsSmallSol (A : Fin 3 → Fin 3 → R3 → ℝ) (q : R3 → ℝ) (r₀ : ℝ) (v u : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧ (∀ x ∈ cubeQ, -lapW u x + bForm A q u x = 0) ∧
    (∀ x ∈ cubeQc \ cubeQ, u x = v x) ∧ XNormLe (fun x => u x - v x) r₀

/-- Boundary Neumann `L²(∂Q)` squared norm `‖∂_ν f‖²_{L²(∂Q)}` summed over the 6 faces of `Q`. -/
noncomputable def faceSq (f : R3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i 0 y)) ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i π y)) ^ 2)

/-- Small-data Neumann proximity hypothesis `D(δ)`: for every small entire harmonic datum `v`
with `‖v‖_{C³(Q̄)} ≤ ρ₀` and all small solutions `u₁, u₂`, `‖∂_ν(u₁ - u₂)‖_{L²(∂Q)} ≤ δ`. -/
def QGDataClose (ρ₀ r₀ δ : ℝ) (A₁ : Fin 3 → Fin 3 → R3 → ℝ) (q₁ : R3 → ℝ)
    (A₂ : Fin 3 → Fin 3 → R3 → ℝ) (q₂ : R3 → ℝ) : Prop :=
  ∀ v, IsEntireHarmonic v → C3Le v ρ₀ →
    ∀ u₁ u₂, IsSmallSol A₁ q₁ r₀ v u₁ → IsSmallSol A₂ q₂ r₀ v u₂ →
      faceSq (fun x => u₁ x - u₂ x) ≤ δ ^ 2

/-- Joint `L²(Q)` error `‖A₁ - A₂‖_{L²(Q)} + ‖q₁ - q₂‖_{L²(Q)}` (Frobenius norm on `A`). -/
noncomputable def coeffL2Diff (A₁ : Fin 3 → Fin 3 → R3 → ℝ) (q₁ : R3 → ℝ)
    (A₂ : Fin 3 → Fin 3 → R3 → ℝ) (q₂ : R3 → ℝ) : ℝ :=
  √(∑ i, ∑ j, ∫ x in cubeQ, (A₁ i j x - A₂ i j x) ^ 2) +
    √(∫ x in cubeQ, (q₁ x - q₂ x) ^ 2)

/-- **Theorem 1 (Quadratic-Gradient Calderón Logarithmic Stability — Theorem Q):**
For `-Δ u + ⟨A(x) ∇u, ∇u⟩ + q(x) u² = 0` on `Q = (0, π)³`, for any `0 < a < π / 2`, `M > 0`,
and any small-data parameters `ρ₀, r₀ > 0`, there exist `C > 0` and `0 < δ₀ < 1` such that for
all admissible coefficient pairs `(A₁, q₁), (A₂, q₂) ∈ 𝒞(a, M)` and all `0 < δ ≤ δ₀`,
`QGDataClose ρ₀ r₀ δ A₁ q₁ A₂ q₂` implies
`‖A₁ - A₂‖_{L²(Q)} + ‖q₁ - q₂‖_{L²(Q)} ≤ C (log (1 / δ))⁻²`. -/
theorem quadratic_gradient_calderon_log_stability_3d
    {a M ρ₀ r₀ : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ (A₁ A₂ : Fin 3 → Fin 3 → R3 → ℝ) (q₁ q₂ : R3 → ℝ),
        QGClass a M A₁ q₁ → QGClass a M A₂ q₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → QGDataClose ρ₀ r₀ δ A₁ q₁ A₂ q₂ →
          coeffL2Diff A₁ q₁ A₂ q₂ ≤ C * Real.log (1 / δ) ^ (-2 : ℝ) := by
  sorry

/-- **Theorem 2 (Small-Data Forward Solvability — Proposition F):**
For any `0 < a < π / 2`, `M : ℝ`, and `r₀ > 0`, there exists `ρ₁ > 0` such that for every
`(A, q) ∈ 𝒞(a, M)` and every entire harmonic datum `v` with `‖v‖_{C³(Q̄)} ≤ ρ₁`, there exists
a `C²(Q̄)` small solution `u` of `-Δ u + ⟨A ∇u, ∇u⟩ + q u² = 0` with `u = v` on `∂Q` and
`‖u - v‖_X ≤ r₀` (certifying non-vacuity of `IsSmallSol` and `QGDataClose`). -/
theorem quadratic_gradient_small_data_solvability_3d
    {a M r₀ : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ (A : Fin 3 → Fin 3 → R3 → ℝ) (q : R3 → ℝ), QGClass a M A q →
        ∀ v : R3 → ℝ, IsEntireHarmonic v → C3Le v ρ₁ →
          ∃ u, IsSmallSol A q r₀ v u := by
  sorry

/-- **Theorem 3 (Non-Vacuity of Admissible Class `𝒞(a, M)` with Nonzero Matrix `A` and Potential `q`):**
For every `0 < a < π / 2` and `M > 0`, there exist `(A, q) ∈ 𝒞(a, M)` with both `q ≠ 0` and
`A 0 0 ≠ 0`. -/
theorem quadratic_gradient_class_nonvacuity_witness_3d
    {a M : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ (A : Fin 3 → Fin 3 → R3 → ℝ) (q : R3 → ℝ),
      QGClass a M A q ∧ q ≠ 0 ∧ A 0 0 ≠ 0 := by
  sorry

end QuadGradCalderon3DChallenge
