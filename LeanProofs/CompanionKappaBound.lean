/-
Copyright (c) 2026 René Zander. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: René Zander
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverse-Norm Bounds for Balanced Companion Realizations

This file formalizes Theorem `thm:companion-kappa-bound` from `paper/companion_kappa_bound.tex`.

Let `H` be a complex Banach (in particular Hilbert) space, let `Xtilde : H →L[ℂ] H` satisfy
`‖Xtilde‖ ≤ 1`, and let `m + 1 ≥ 1` be the companion dimension. Given normalized denominator
coefficients `q_tilde : Fin (m + 1) → ℂ` (representing `q_k / q_0` for `k = 1, ..., m + 1`),
subnormalization `α > 0`, and balancing scale `γ > 0`, we construct the companion feedback
operator `L`, its exact block factorization `L = U ∘ T`, and prove:

1. `L` is invertible whenever `q̃(X) = I + ∑_{k=1}^{m+1} q̃_k α^k X̃^k` is invertible, with
   inverse `L⁻¹ = T⁻¹ ∘ U⁻¹`.
2. For `m = 0` (degree 1), `‖L⁻¹‖ ≤ ‖q0‖ * κ` whenever `‖q(X)⁻¹‖ ≤ κ`.
3. For general `m ≥ 0`,
   `‖L⁻¹‖ ≤ (∑ r : Fin (m + 1), γ ^ r.val) * max (‖q0‖ * κ) 1 * ((β + √(β^2 + 4)) / 2)`.
-/

open scoped BigOperators

namespace CompanionKappaBound

/-- Orthogonal direct sum `H^(m+1)` equipped with the `ℓ²` norm. -/
abbrev BlockSpace (m : ℕ) (H : Type*) := PiLp 2 (fun _ : Fin (m + 1) => H)

section Helpers

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Build a continuous linear operator on `BlockSpace m H` from an `(m+1) × (m+1)` block matrix
of continuous linear operators on `H`. -/
noncomputable def blockCLM (M : Fin (m + 1) → Fin (m + 1) → (H →L[ℂ] H)) :
    BlockSpace m H →L[ℂ] BlockSpace m H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m + 1) => H)).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin (m + 1), (M i j).comp (ContinuousLinearMap.proj j)).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m + 1) => H)).toContinuousLinearMap

@[simp]
lemma blockCLM_apply (M : Fin (m + 1) → Fin (m + 1) → (H →L[ℂ] H))
    (v : BlockSpace m H) (i : Fin (m + 1)) :
    blockCLM M v i = ∑ j : Fin (m + 1), M i j (v j) := by
  simp [blockCLM]

/-- The `ℓ²` norm squared of `v : BlockSpace m H` is the sum of squared norms of its blocks. -/
lemma norm_sq_blockSpace {m : ℕ} {H : Type*} [NormedAddCommGroup H] (v : BlockSpace m H) :
    ‖v‖ ^ 2 = ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := by
  simpa [Real.rpow_two] using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin (m + 1) => H) v

/-- Operator-norm bound for powers of a contraction `‖Xtilde‖ ≤ 1`. -/
lemma opNorm_pow_le_one {Xtilde : H →L[ℂ] H} (hX : ‖Xtilde‖ ≤ 1) (n : ℕ) :
    ‖Xtilde ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ k ih =>
    calc ‖Xtilde ^ (k + 1)‖ = ‖Xtilde ^ k * Xtilde‖ := by rw [pow_succ]
      _ ≤ ‖Xtilde ^ k‖ * ‖Xtilde‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hX (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Elementary 2-variable singular-value inequality:
for `β ≥ 0` and `s = (β + √(β^2 + 4)) / 2`, we have `(x + β y)^2 + y^2 ≤ s^2 (x^2 + y^2)`. -/
lemma two_by_two_shear_bound {β x y : ℝ} (hβ : 0 ≤ β) :
    (x + β * y) ^ 2 + y ^ 2 ≤ ((β + Real.sqrt (β ^ 2 + 4)) / 2) ^ 2 * (x ^ 2 + y ^ 2) := by
  set r := Real.sqrt (β ^ 2 + 4) with hr_def
  have hr_sq : r ^ 2 = β ^ 2 + 4 := Real.sq_sqrt (by positivity)
  set s := (β + r) / 2 with hs_def
  have hs_pos : 0 < s := by
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    rw [hs_def]
    linarith
  have hs_eq : s ^ 2 = β * s + 1 := by
    rw [hs_def]
    nlinarith [hr_sq]
  have hdiff :
      s ^ 2 * (x ^ 2 + y ^ 2) - ((x + β * y) ^ 2 + y ^ 2) =
        (β / s) * (s * x - y) ^ 2 := by
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    field_simp [hs_ne]
    calc s * (s ^ 2 * (x ^ 2 + y ^ 2) - ((x + y * β) ^ 2 + y ^ 2))
        = s * ((β * s + 1) * (x ^ 2 + y ^ 2) - ((x + y * β) ^ 2 + y ^ 2)) := by rw [hs_eq]
      _ = β * (s ^ 2 * x ^ 2 - 2 * s * x * y + (s ^ 2 - β * s) * y ^ 2) := by ring
      _ = β * (s ^ 2 * x ^ 2 - 2 * s * x * y + 1 * y ^ 2) := by rw [hs_eq]; ring
      _ = β * (s * x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ (β / s) * (s * x - y) ^ 2 :=
    mul_nonneg (div_nonneg hβ (le_of_lt hs_pos)) (sq_nonneg _)
  change (x + β * y) ^ 2 + y ^ 2 ≤ s ^ 2 * (x ^ 2 + y ^ 2)
  linarith [hdiff, hnonneg]

end Helpers

section MainConstruction

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Companion coefficient `a_k = q̃_k * α^k / γ^(k-1)` indexed by `k : Fin (m + 1)`
(representing degree `k.val + 1`). -/
noncomputable def coeffA (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (k : Fin (m + 1)) : ℂ :=
  q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ k.val

/-- Normalized denominator operator `q̃(X) = I + ∑_{k=0}^{m} q̃_k α^{k+1} X̃^{k+1}`. -/
noncomputable def qTildeOp (q_tilde : Fin (m + 1) → ℂ) (α : ℝ) (Xtilde : H →L[ℂ] H) :
    H →L[ℂ] H :=
  1 + ∑ k : Fin (m + 1), (q_tilde k * (α : ℂ) ^ (k.val + 1)) • (Xtilde ^ (k.val + 1))

/-- Upper-triangular off-diagonal block `u_j = γ^{-(j+1)} ∑_{k > j} q̃_k α^{k+1} X̃^{k-j}`
for `j : Fin m` (representing column `j.succ`). -/
noncomputable def uBlock (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (Xtilde : H →L[ℂ] H)
    (j : Fin m) : H →L[ℂ] H :=
  ∑ k : Fin (m + 1),
    if j.val < k.val then
      (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (j.val + 1)) • (Xtilde ^ (k.val - j.val))
    else 0

/-- Companion feedback operator `L = I - A_tilde ⊗ X_tilde` on `BlockSpace m H`. -/
noncomputable def companionL (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (Xtilde : H →L[ℂ] H) :
    BlockSpace m H →L[ℂ] BlockSpace m H :=
  blockCLM fun i j =>
    if i = 0 then
      (if j = 0 then (1 : H →L[ℂ] H) else 0) + (coeffA q_tilde α γ j) • Xtilde
    else if i.val = j.val + 1 then
      -((γ : ℂ) • Xtilde)
    else if i = j then
      1
    else
      0

/-- Lower-bidiagonal shift operator `T = I - (γ S) ⊗ X_tilde` on `BlockSpace m H`. -/
noncomputable def shiftT (m : ℕ) (γ : ℝ) (Xtilde : H →L[ℂ] H) :
    BlockSpace m H →L[ℂ] BlockSpace m H :=
  blockCLM fun i j =>
    if i = j then
      1
    else if i.val = j.val + 1 then
      -((γ : ℂ) • Xtilde)
    else
      0

/-- Exact inverse `T⁻¹` of `shiftT`, with `(i, j)` block `(γ X_tilde)^(i - j)` for `j ≤ i`. -/
noncomputable def shiftTInv (m : ℕ) (γ : ℝ) (Xtilde : H →L[ℂ] H) :
    BlockSpace m H →L[ℂ] BlockSpace m H :=
  blockCLM fun i j =>
    if j.val ≤ i.val then
      ((γ : ℂ) ^ (i.val - j.val)) • (Xtilde ^ (i.val - j.val))
    else
      0

/-- Block upper-triangular factor `U` with `q̃(X)` at `(0, 0)`, `uBlock j` at `(0, j.succ)`,
and `I` on the remaining diagonal. -/
noncomputable def upperU (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (Xtilde : H →L[ℂ] H) :
    BlockSpace m H →L[ℂ] BlockSpace m H :=
  blockCLM fun i j =>
    if i = 0 then
      Fin.cases (qTildeOp q_tilde α Xtilde) (fun j' => uBlock q_tilde α γ Xtilde j') j
    else if i = j then
      1
    else
      0

/-- Inverse `U⁻¹` of `upperU` given an inverse `qTildeInv` of `q̃(X)`. -/
noncomputable def upperUInv (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ)
    (Xtilde qTildeInv : H →L[ℂ] H) : BlockSpace m H →L[ℂ] BlockSpace m H :=
  blockCLM fun i j =>
    if i = 0 then
      Fin.cases qTildeInv (fun j' => -(qTildeInv.comp (uBlock q_tilde α γ Xtilde j'))) j
    else if i = j then
      1
    else
      0

/-- Row-wise upper bound `β_j = γ^{-(j+1)} ∑_{k > j} |q̃_k| α^{k+1}` for `j : Fin m`. -/
noncomputable def betaJ (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (j : Fin m) : ℝ :=
  (∑ k : Fin (m + 1), if j.val < k.val then ‖q_tilde k‖ * α ^ (k.val + 1) else 0) /
    γ ^ (j.val + 1)

/-- Combined off-diagonal bound `β = √(∑_j β_j^2)`. -/
noncomputable def betaBound (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin m, betaJ q_tilde α γ j ^ 2)

lemma shiftT_apply_zero (m : ℕ) (γ : ℝ) (Xtilde : H →L[ℂ] H) (v : BlockSpace m H) :
    shiftT m γ Xtilde v 0 = v 0 := by
  rw [shiftT, blockCLM_apply]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro j _ hj
    have h0 : (0 : Fin (m + 1)) ≠ j := hj.symm
    simp [h0]
  · simp

lemma shiftT_apply_succ (m : ℕ) (γ : ℝ) (Xtilde : H →L[ℂ] H) (v : BlockSpace m H) (i : Fin m) :
    shiftT m γ Xtilde v i.succ = v i.succ - (γ : ℂ) • Xtilde (v i.castSucc) := by
  rw [shiftT, blockCLM_apply]
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsum :
      (∑ j : Fin (m + 1),
        (if i.succ = j then (1 : H →L[ℂ] H)
         else if i.succ.val = j.val + 1 then -((γ : ℂ) • Xtilde)
         else 0) (v j))
      = v i.succ + (-((γ : ℂ) • Xtilde)) (v i.castSucc) := by
    rw [Finset.sum_eq_add i.succ i.castSucc hne]
    · simp [hne, Fin.val_succ, Fin.val_castSucc]
    · intro j _ ⟨hj1, hj2⟩
      have h1 : i.succ ≠ j := fun h => hj1 h.symm
      have h2 : i.val ≠ j.val := fun h => hj2 (Fin.ext h.symm)
      simp [h1, h2]
    · simp
    · simp
  rw [hsum]
  simp [sub_eq_add_neg]

lemma shiftT_comp_shiftTInv (m : ℕ) (γ : ℝ) (Xtilde : H →L[ℂ] H) :
    (shiftT m γ Xtilde).comp (shiftTInv m γ Xtilde) = 1 := by
  ext v i
  refine Fin.cases ?_ ?_ i
  · simp only [ContinuousLinearMap.comp_apply, shiftT_apply_zero]
    change shiftTInv m γ Xtilde v 0 = v 0
    rw [shiftTInv, blockCLM_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro j _ hj
      have : ¬ j.val ≤ 0 := fun hle => hj (Fin.ext (Nat.le_zero.mp hle))
      simp [this]
    · simp
  · intro i'
    simp only [ContinuousLinearMap.comp_apply, shiftT_apply_succ]
    change shiftTInv m γ Xtilde v i'.succ - (γ : ℂ) • Xtilde (shiftTInv m γ Xtilde v i'.castSucc) =
      v i'.succ
    rw [shiftTInv, blockCLM_apply, blockCLM_apply]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i'.succ]
    · simp
    · intro j _ hj
      by_cases hle : j.val ≤ i'.castSucc.val
      · have hle' : j.val ≤ i'.succ.val := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hle ⊢
          omega
        have hsub : i'.succ.val - j.val = (i'.castSucc.val - j.val) + 1 := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hle ⊢
          omega
        simp only [hle, hle', ↓reduceIte, hsub]
        simp [pow_succ', smul_smul]
      · have hnot' : ¬ j.val ≤ i'.succ.val := by
          intro h
          apply hj
          ext
          simp only [Fin.val_succ, Fin.val_castSucc] at h hle ⊢
          omega
        simp only [hle, hnot', ↓reduceIte]
        simp
    · simp

lemma shiftTInv_comp_shiftT (m : ℕ) (γ : ℝ) (Xtilde : H →L[ℂ] H) :
    (shiftTInv m γ Xtilde).comp (shiftT m γ Xtilde) = 1 := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply]
  change shiftTInv m γ Xtilde (shiftT m γ Xtilde v) i = v i
  rw [shiftTInv, blockCLM_apply]
  refine Fin.induction ?_ ?_ i
  · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [shiftT_apply_zero]
    · intro j _ hj
      have : ¬ j.val ≤ 0 := fun hle => hj (Fin.ext (Nat.le_zero.mp hle))
      simp [this]
    · simp
  · intro i' ih
    have hsplit :
        (∑ j : Fin (m + 1),
          (if j.val ≤ i'.succ.val then
            ((γ : ℂ) ^ (i'.succ.val - j.val)) • (Xtilde ^ (i'.succ.val - j.val))
          else 0) (shiftT m γ Xtilde v j))
        = shiftT m γ Xtilde v i'.succ +
          (γ : ℂ) • Xtilde (∑ j : Fin (m + 1),
            (if j.val ≤ i'.castSucc.val then
              ((γ : ℂ) ^ (i'.castSucc.val - j.val)) • (Xtilde ^ (i'.castSucc.val - j.val))
            else 0) (shiftT m γ Xtilde v j)) := by
      rw [map_sum, Finset.smul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'.succ)]
      congr 1
      · simp
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'.succ)]
        have hzero :
            (γ : ℂ) • Xtilde ((if i'.succ.val ≤ i'.castSucc.val then
              ((γ : ℂ) ^ (i'.castSucc.val - i'.succ.val)) •
                (Xtilde ^ (i'.castSucc.val - i'.succ.val))
            else 0) (shiftT m γ Xtilde v i'.succ)) = 0 := by
          simp
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ i'.succ := (Finset.mem_erase.mp hj).1
        by_cases hle : j.val ≤ i'.castSucc.val
        · have hle' : j.val ≤ i'.succ.val := by
            simp only [Fin.val_succ, Fin.val_castSucc] at hle ⊢
            omega
          have hsub : i'.succ.val - j.val = (i'.castSucc.val - j.val) + 1 := by
            simp only [Fin.val_succ, Fin.val_castSucc] at hle ⊢
            omega
          simp only [hle, hle', ↓reduceIte, hsub]
          simp [pow_succ', smul_smul]
        · have hnot' : ¬ j.val ≤ i'.succ.val := by
            intro h
            apply hjne
            ext
            simp only [Fin.val_succ, Fin.val_castSucc] at h hle ⊢
            omega
          simp only [hle, hnot', ↓reduceIte]
          simp
    rw [hsplit, ih, shiftT_apply_succ, sub_add_cancel]

/-- Lemma `lem:shift-inv`: `‖T⁻¹‖ ≤ ∑_{r=0}^{m} γ^r` when `0 ≤ γ` and `‖Xtilde‖ ≤ 1`. -/
lemma norm_shiftTInv_le (m : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {Xtilde : H →L[ℂ] H} (hX : ‖Xtilde‖ ≤ 1) :
    ‖shiftTInv m γ Xtilde‖ ≤ ∑ r : Fin (m + 1), γ ^ r.val := by
  let shiftPow : Fin (m + 1) → (BlockSpace m H →L[ℂ] BlockSpace m H) := fun r =>
    blockCLM fun i j =>
      if i.val = j.val + r.val then
        ((γ : ℂ) ^ r.val) • (Xtilde ^ r.val)
      else 0
  have hdecomp : shiftTInv m γ Xtilde = ∑ r : Fin (m + 1), shiftPow r := by
    ext v i
    have hsum_apply :
        (∑ r : Fin (m + 1), shiftPow r) v i = ∑ r : Fin (m + 1), shiftPow r v i := by
      simp
    rw [hsum_apply]
    simp only [shiftTInv, shiftPow, blockCLM_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hle : j.val ≤ i.val
    · let r0 : Fin (m + 1) := ⟨i.val - j.val, by omega⟩
      rw [Finset.sum_eq_single r0]
      · have heq : i.val = j.val + r0.val := by simp [r0]; omega
        simp only [heq, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left]
      · intro r _ hr
        have hne : i.val ≠ j.val + r.val := by
          intro h; apply hr; ext; simp only [r0]; omega
        simp [hne]
      · simp
    · simp only [hle, ↓reduceIte]
      change (0 : H) = _
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : i.val ≠ j.val + r.val := by omega
      simp [hne]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hγ r.val) fun v => ?_
  have hsq : ‖shiftPow r v‖ ^ 2 ≤ (γ ^ r.val * ‖v‖) ^ 2 := by
    rw [norm_sq_blockSpace, mul_pow, norm_sq_blockSpace, Finset.mul_sum]
    let s : Finset (Fin (m + 1)) := Finset.univ.filter fun i => r.val ≤ i.val
    let g : Fin (m + 1) → Fin (m + 1) := fun i => ⟨i.val - r.val, by omega⟩
    have hstep1 :
        ∑ i : Fin (m + 1), ‖shiftPow r v i‖ ^ 2
        ≤ ∑ i ∈ s, (γ ^ r.val) ^ 2 * ‖v (g i)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : r.val ≤ i.val
      · simp only [h, ↓reduceIte, shiftPow, blockCLM_apply]
        rw [Finset.sum_eq_single (g i)]
        · have heq : i.val = (g i).val + r.val := by simp [g]; omega
          simp only [heq, ↓reduceIte]
          change ‖(γ : ℂ) ^ r.val • (Xtilde ^ r.val) (v (g i))‖ ^ 2 ≤ _
          have hXr : ‖Xtilde ^ r.val‖ ≤ 1 := opNorm_pow_le_one hX r.val
          have hnorm :
              ‖(γ : ℂ) ^ r.val • (Xtilde ^ r.val) (v (g i))‖ ≤ γ ^ r.val * ‖v (g i)‖ := by
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ]
            have h1 : ‖(Xtilde ^ r.val) (v (g i))‖ ≤ ‖v (g i)‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans <|
                (mul_le_mul_of_nonneg_right hXr (norm_nonneg _)).trans (by rw [one_mul])
            exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ r.val)
          have hsq' : ‖(γ : ℂ) ^ r.val • (Xtilde ^ r.val) (v (g i))‖ ^ 2 ≤
              (γ ^ r.val * ‖v (g i)‖) ^ 2 := by
            nlinarith [norm_nonneg ((γ : ℂ) ^ r.val • (Xtilde ^ r.val) (v (g i))),
              mul_nonneg (pow_nonneg hγ r.val) (norm_nonneg (v (g i)))]
          simpa [mul_pow] using hsq'
        · intro j _ hj
          have hne : i.val ≠ j.val + r.val := by
            intro heq; apply hj; ext; simp only [g]; omega
          simp [hne]
        · simp
      · simp only [h, ↓reduceIte, shiftPow, blockCLM_apply]
        have hzero :
            (∑ j : Fin (m + 1),
              (if i.val = j.val + r.val then ((γ : ℂ) ^ r.val) • (Xtilde ^ r.val) else 0) (v j))
            = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i.val ≠ j.val + r.val := by omega
          simp [hne]
        simp [hzero]
    have hinj : Set.InjOn g s := by
      intro i hi j hj hij
      simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi hj
      have hval : i.val - r.val = j.val - r.val := congrArg Fin.val hij
      ext
      omega
    have hstep2 :
        ∑ i ∈ s, (γ ^ r.val) ^ 2 * ‖v (g i)‖ ^ 2
        ≤ ∑ j : Fin (m + 1), (γ ^ r.val) ^ 2 * ‖v j‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun j => (γ ^ r.val) ^ 2 * ‖v j‖ ^ 2) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ?_
      positivity
    exact hstep1.trans hstep2
  nlinarith [norm_nonneg (shiftPow r v), mul_nonneg (pow_nonneg hγ r.val) (norm_nonneg v)]

lemma upperU_apply_zero (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (Xtilde : H →L[ℂ] H)
    (v : BlockSpace m H) :
    upperU q_tilde α γ Xtilde v 0 =
      qTildeOp q_tilde α Xtilde (v 0) + ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ) := by
  rw [upperU, blockCLM_apply, Fin.sum_univ_succ]
  simp

lemma upperU_apply_succ (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ) (Xtilde : H →L[ℂ] H)
    (v : BlockSpace m H) (i : Fin m) :
    upperU q_tilde α γ Xtilde v i.succ = v i.succ := by
  rw [upperU, blockCLM_apply, Finset.sum_eq_single i.succ]
  · simp
  · intro j _ hj
    have hne : i.succ ≠ j := hj.symm
    simp [hne]
  · simp

lemma upperUInv_apply_zero (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ)
    (Xtilde qTildeInv : H →L[ℂ] H) (v : BlockSpace m H) :
    upperUInv q_tilde α γ Xtilde qTildeInv v 0 =
      qTildeInv (v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ)) := by
  rw [upperUInv, blockCLM_apply, Fin.sum_univ_succ]
  simp [map_sum, sub_eq_add_neg]

lemma upperUInv_apply_succ (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ)
    (Xtilde qTildeInv : H →L[ℂ] H) (v : BlockSpace m H) (i : Fin m) :
    upperUInv q_tilde α γ Xtilde qTildeInv v i.succ = v i.succ := by
  rw [upperUInv, blockCLM_apply, Finset.sum_eq_single i.succ]
  · simp
  · intro j _ hj
    have hne : i.succ ≠ j := hj.symm
    simp [hne]
  · simp

/-- Lemma `lem:LU-factorization`: Exact block factorization `L = U ∘ T`. -/
lemma companionL_eq_upperU_comp_shiftT (q_tilde : Fin (m + 1) → ℂ) (α : ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (Xtilde : H →L[ℂ] H) :
    companionL q_tilde α γ Xtilde = (upperU q_tilde α γ Xtilde).comp (shiftT m γ Xtilde) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  ext v i
  refine Fin.cases ?_ ?_ i
  · -- Row 0
    simp only [ContinuousLinearMap.comp_apply, upperU_apply_zero, shiftT_apply_zero]
    have hTsucc :
        ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (shiftT m γ Xtilde v j.succ) =
          ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ) -
          ∑ j : Fin m, (γ : ℂ) • uBlock q_tilde α γ Xtilde j (Xtilde (v j.castSucc)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [shiftT_apply_succ, map_sub, map_smul]
    rw [hTsucc]
    rw [companionL, blockCLM_apply]
    simp only [↓reduceIte]
    have hL0 :
        ∑ j : Fin (m + 1),
          ((if j = 0 then (1 : H →L[ℂ] H) else 0) + coeffA q_tilde α γ j • Xtilde) (v j) =
        v 0 + (coeffA q_tilde α γ 0 • Xtilde) (v 0) +
          ∑ j : Fin m, (coeffA q_tilde α γ j.succ • Xtilde) (v j.succ) := by
      rw [Fin.sum_univ_succ]
      simp [add_assoc]
    rw [hL0]
    let uExt : Fin (m + 1) → (H →L[ℂ] H) := fun j =>
      ∑ k : Fin (m + 1),
        if j.val ≤ k.val then
          (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.val) • (Xtilde ^ (k.val + 1 - j.val))
        else 0
    have hqTilde : qTildeOp q_tilde α Xtilde = 1 + uExt 0 := by
      simp [qTildeOp, uExt]
    have huExt_succ : ∀ j : Fin m, uBlock q_tilde α γ Xtilde j = uExt j.succ := by
      intro j
      ext x
      change (∑ k : Fin (m + 1),
          if j.val < k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (j.val + 1)) • (Xtilde ^ (k.val - j.val))
          else 0) x =
        (∑ k : Fin (m + 1),
          if j.succ.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.succ.val) •
              (Xtilde ^ (k.val + 1 - j.succ.val))
          else 0) x
      rw [show (∑ k : Fin (m + 1),
          if j.val < k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (j.val + 1)) • (Xtilde ^ (k.val - j.val))
          else 0) x =
        ∑ k : Fin (m + 1),
          (if j.val < k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (j.val + 1)) • (Xtilde ^ (k.val - j.val))
          else 0) x by simp]
      rw [show (∑ k : Fin (m + 1),
          if j.succ.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.succ.val) •
              (Xtilde ^ (k.val + 1 - j.succ.val))
          else 0) x =
        ∑ k : Fin (m + 1),
          (if j.succ.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.succ.val) •
              (Xtilde ^ (k.val + 1 - j.succ.val))
          else 0) x by simp]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_succ]
      by_cases h : j.val < k.val
      · have hle : j.val + 1 ≤ k.val := h
        have hsub : k.val + 1 - (j.val + 1) = k.val - j.val := by omega
        simp only [h, hle, ↓reduceIte, hsub]
      · have hnot : ¬ j.val + 1 ≤ k.val := by omega
        simp only [h, hnot, ↓reduceIte]
    have hstep_uExt : ∀ (j : Fin m) (x : H),
        uExt j.castSucc x - (γ : ℂ) • uExt j.succ (Xtilde x) =
          (coeffA q_tilde α γ j.castSucc) • Xtilde x := by
      intro j x
      change (∑ k : Fin (m + 1),
          if j.castSucc.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.castSucc.val) •
              (Xtilde ^ (k.val + 1 - j.castSucc.val))
          else 0) x -
        (γ : ℂ) • (∑ k : Fin (m + 1),
          if j.succ.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.succ.val) •
              (Xtilde ^ (k.val + 1 - j.succ.val))
          else 0) (Xtilde x) = _
      rw [show (∑ k : Fin (m + 1),
          if j.castSucc.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.castSucc.val) •
              (Xtilde ^ (k.val + 1 - j.castSucc.val))
          else 0) x =
        ∑ k : Fin (m + 1),
          (if j.castSucc.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.castSucc.val) •
              (Xtilde ^ (k.val + 1 - j.castSucc.val))
          else 0) x by simp]
      rw [show (∑ k : Fin (m + 1),
          if j.succ.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.succ.val) •
              (Xtilde ^ (k.val + 1 - j.succ.val))
          else 0) (Xtilde x) =
        ∑ k : Fin (m + 1),
          (if j.succ.val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.succ.val) •
              (Xtilde ^ (k.val + 1 - j.succ.val))
          else 0) (Xtilde x) by simp]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j.castSucc]
      · simp only [Fin.val_castSucc, Fin.val_succ]
        have hnot : ¬ j.val + 1 ≤ j.val := by omega
        have hsub : j.val + 1 - j.val = 1 := by omega
        simp [hnot, hsub, coeffA]
      · intro k _ hk
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hle : j.val ≤ k.val
        · have hle' : j.val + 1 ≤ k.val := by
            have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
            omega
          have hsub : k.val + 1 - j.val = (k.val + 1 - (j.val + 1)) + 1 := by omega
          simp only [hle, hle', ↓reduceIte, hsub]
          have hpow : (Xtilde ^ (k.val + 1 - (j.val + 1) + 1)) x =
              (Xtilde ^ (k.val + 1 - (j.val + 1))) (Xtilde x) := by
            rw [pow_succ]
            rfl
          have hcoef :
              q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.val =
                (γ : ℂ) * (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (j.val + 1)) := by
            field_simp [hγC]
            rw [pow_succ]
            ring
          change (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ j.val) •
              (Xtilde ^ (k.val + 1 - (j.val + 1) + 1)) x -
            (γ : ℂ) • ((q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (j.val + 1)) •
              (Xtilde ^ (k.val + 1 - (j.val + 1))) (Xtilde x)) = 0
          rw [hpow, smul_smul, ← hcoef, sub_self]
        · have hnot' : ¬ j.val + 1 ≤ k.val := by omega
          simp only [hle, hnot', ↓reduceIte]
          simp
      · simp
    have hlast_uExt : ∀ x : H,
        uExt (Fin.last m) x = (coeffA q_tilde α γ (Fin.last m)) • Xtilde x := by
      intro x
      change (∑ k : Fin (m + 1),
          if (Fin.last m).val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (Fin.last m).val) •
              (Xtilde ^ (k.val + 1 - (Fin.last m).val))
          else 0) x = _
      rw [show (∑ k : Fin (m + 1),
          if (Fin.last m).val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (Fin.last m).val) •
              (Xtilde ^ (k.val + 1 - (Fin.last m).val))
          else 0) x =
        ∑ k : Fin (m + 1),
          (if (Fin.last m).val ≤ k.val then
            (q_tilde k * (α : ℂ) ^ (k.val + 1) / (γ : ℂ) ^ (Fin.last m).val) •
              (Xtilde ^ (k.val + 1 - (Fin.last m).val))
          else 0) x by simp]
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [coeffA]
      · intro k _ hk
        have hnot : ¬ (Fin.last m).val ≤ k.val := by
          intro h; apply hk; ext; simp only [Fin.val_last] at h ⊢; omega
        simp only [hnot, ↓reduceIte]
        rfl
      · simp
    rw [hqTilde]
    change v 0 + (coeffA q_tilde α γ 0 • Xtilde) (v 0) +
        ∑ j : Fin m, (coeffA q_tilde α γ j.succ • Xtilde) (v j.succ) =
      v 0 + uExt 0 (v 0) +
        (∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ) -
          ∑ j : Fin m, (γ : ℂ) • uBlock q_tilde α γ Xtilde j (Xtilde (v j.castSucc)))
    simp_rw [huExt_succ]
    have hsum_cast :
        (coeffA q_tilde α γ 0 • Xtilde) (v 0) +
          ∑ j : Fin m, (coeffA q_tilde α γ j.succ • Xtilde) (v j.succ) =
        ∑ j : Fin (m + 1), (coeffA q_tilde α γ j) • Xtilde (v j) := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [add_assoc, hsum_cast, Fin.sum_univ_castSucc]
    simp_rw [← hstep_uExt, ← hlast_uExt]
    rw [Finset.sum_sub_distrib]
    have hreindex :
        ∑ j : Fin m, uExt j.castSucc (v j.castSucc) + uExt (Fin.last m) (v (Fin.last m)) =
        uExt 0 (v 0) + ∑ j : Fin m, uExt j.succ (v j.succ) := by
      rw [← Fin.sum_univ_castSucc (f := fun j => uExt j (v j)),
        Fin.sum_univ_succ (f := fun j => uExt j (v j))]
    have h1 :
        v 0 + (∑ x : Fin m, uExt x.castSucc (v x.castSucc) -
          ∑ x : Fin m, (γ : ℂ) • uExt x.succ (Xtilde (v x.castSucc)) +
          uExt (Fin.last m) (v (Fin.last m))) =
        v 0 + (uExt 0 (v 0) + ∑ x : Fin m, uExt x.succ (v x.succ) -
          ∑ x : Fin m, (γ : ℂ) • uExt x.succ (Xtilde (v x.castSucc))) := by
      congr 1
      rw [sub_add_eq_add_sub, hreindex]
    simpa [add_assoc, add_sub_assoc] using h1
  · -- Rows `i' + 1`
    intro i'
    simp only [ContinuousLinearMap.comp_apply, upperU_apply_succ, shiftT_apply_succ]
    rw [companionL, blockCLM_apply]
    have hne : i'.succ ≠ i'.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Finset.sum_eq_add i'.succ i'.castSucc hne]
    · have h0 : i'.succ ≠ 0 := Fin.succ_ne_zero i'
      simp [h0, Fin.val_succ, Fin.val_castSucc, sub_eq_add_neg]
    · intro j _ ⟨hj1, hj2⟩
      have h0 : i'.succ ≠ 0 := Fin.succ_ne_zero i'
      have h1 : i'.succ ≠ j := fun h => hj1 h.symm
      have h2 : i'.val ≠ j.val := fun h => hj2 (Fin.ext h.symm)
      simp [h0, h1, h2]
    · simp
    · simp

lemma upperU_comp_upperUInv (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ)
    (Xtilde qTildeInv : H →L[ℂ] H)
    (hright : (qTildeOp q_tilde α Xtilde).comp qTildeInv = 1) :
    (upperU q_tilde α γ Xtilde).comp (upperUInv q_tilde α γ Xtilde qTildeInv) = 1 := by
  ext v i
  refine Fin.cases ?_ ?_ i
  · simp only [ContinuousLinearMap.comp_apply, upperU_apply_zero, upperUInv_apply_zero,
      upperUInv_apply_succ]
    change qTildeOp q_tilde α Xtilde
        (qTildeInv (v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ))) +
        ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ) = v 0
    have hmul : qTildeOp q_tilde α Xtilde (qTildeInv (v 0 -
        ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ))) =
        v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ) := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun f => f (v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ))) hright
    rw [hmul, sub_add_cancel]
  · intro i'
    simp only [ContinuousLinearMap.comp_apply, upperU_apply_succ, upperUInv_apply_succ]
    rfl

lemma upperUInv_comp_upperU (q_tilde : Fin (m + 1) → ℂ) (α γ : ℝ)
    (Xtilde qTildeInv : H →L[ℂ] H)
    (hleft : qTildeInv.comp (qTildeOp q_tilde α Xtilde) = 1) :
    (upperUInv q_tilde α γ Xtilde qTildeInv).comp (upperU q_tilde α γ Xtilde) = 1 := by
  ext v i
  refine Fin.cases ?_ ?_ i
  · simp only [ContinuousLinearMap.comp_apply, upperUInv_apply_zero, upperU_apply_zero,
      upperU_apply_succ, add_sub_cancel_right]
    change qTildeInv (qTildeOp q_tilde α Xtilde (v 0)) = v 0
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (v 0)) hleft
  · intro i'
    simp only [ContinuousLinearMap.comp_apply, upperU_apply_succ, upperUInv_apply_succ]
    rfl

/-- Norm bound on each off-diagonal block `uBlock j`: `‖uBlock j‖ ≤ betaJ j`. -/
lemma norm_uBlock_le (q_tilde : Fin (m + 1) → ℂ) {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ)
    {Xtilde : H →L[ℂ] H} (hX : ‖Xtilde‖ ≤ 1) (j : Fin m) :
    ‖uBlock q_tilde α γ Xtilde j‖ ≤ betaJ q_tilde α γ j := by
  rw [uBlock, betaJ, Finset.sum_div]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : j.val < k.val
  · simp only [h, ↓reduceIte]
    rw [norm_smul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg (le_of_lt hγ)]
    have hXk : ‖Xtilde ^ (k.val - j.val)‖ ≤ 1 := opNorm_pow_le_one hX (k.val - j.val)
    calc (‖q_tilde k‖ * α ^ (k.val + 1) / γ ^ (j.val + 1)) * ‖Xtilde ^ (k.val - j.val)‖
        ≤ (‖q_tilde k‖ * α ^ (k.val + 1) / γ ^ (j.val + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hXk (by positivity)
      _ = ‖q_tilde k‖ * α ^ (k.val + 1) / γ ^ (j.val + 1) := mul_one _
  · simp [h]

/-- Lemma `lem:U-inv`: `‖U⁻¹‖ ≤ max κ_q 1 * ((β + √(β^2 + 4)) / 2)`. -/
lemma norm_upperUInv_le (q_tilde : Fin (m + 1) → ℂ) {α γ κ_q : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) {Xtilde qTildeInv : H →L[ℂ] H}
    (hX : ‖Xtilde‖ ≤ 1) (hκ : ‖qTildeInv‖ ≤ κ_q) :
    ‖upperUInv q_tilde α γ Xtilde qTildeInv‖ ≤
      max κ_q 1 * ((betaBound q_tilde α γ + Real.sqrt (betaBound q_tilde α γ ^ 2 + 4)) / 2) := by
  set β := betaBound q_tilde α γ with hβ_def
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  set M := max κ_q 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMκ : κ_q ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  set s := (β + Real.sqrt (β ^ 2 + 4)) / 2 with hs_def
  have hs0 : 0 ≤ s := by
    rw [hs_def]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 hs0) fun v => ?_
  set x := ‖v 0‖
  set y := Real.sqrt (∑ j : Fin m, ‖v j.succ‖ ^ 2)
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = ∑ j : Fin m, ‖v j.succ‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv_sq : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [norm_sq_blockSpace, Fin.sum_univ_succ, hy_sq]
  have hrow0 : ‖v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ)‖ ≤ x + β * y := by
    have htri : ‖v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ)‖ ≤
        x + ∑ j : Fin m, ‖uBlock q_tilde α γ Xtilde j (v j.succ)‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hsum_le :
        ∑ j : Fin m, ‖uBlock q_tilde α γ Xtilde j (v j.succ)‖ ≤
          ∑ j : Fin m, betaJ q_tilde α γ j * ‖v j.succ‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_uBlock_le q_tilde hα hγ hX j) (norm_nonneg _))
    have hcs : ∑ j : Fin m, betaJ q_tilde α γ j * ‖v j.succ‖ ≤ β * y := by
      have hcs_sq :
          (∑ j : Fin m, betaJ q_tilde α γ j * ‖v j.succ‖) ^ 2 ≤
            (∑ j : Fin m, betaJ q_tilde α γ j ^ 2) * (∑ j : Fin m, ‖v j.succ‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => betaJ q_tilde α γ j)
          (fun j => ‖v j.succ‖)
      have hβ_sq : β ^ 2 = ∑ j : Fin m, betaJ q_tilde α γ j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hprod : (β * y) ^ 2 =
          (∑ j : Fin m, betaJ q_tilde α γ j ^ 2) * (∑ j : Fin m, ‖v j.succ‖ ^ 2) := by
        rw [mul_pow, hβ_sq, hy_sq]
      nlinarith [mul_nonneg hβ hy0, hcs_sq, hprod]
    linarith
  have hU_sq : ‖upperUInv q_tilde α γ Xtilde qTildeInv v‖ ^ 2 ≤ (M * s * ‖v‖) ^ 2 := by
    rw [norm_sq_blockSpace, Fin.sum_univ_succ, upperUInv_apply_zero]
    simp_rw [upperUInv_apply_succ]
    rw [← hy_sq]
    set w := v 0 - ∑ j : Fin m, uBlock q_tilde α γ Xtilde j (v j.succ)
    have h0_norm : ‖qTildeInv w‖ ≤ M * (x + β * y) := by
      have h1 : ‖qTildeInv w‖ ≤ ‖qTildeInv‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖qTildeInv‖ ≤ M := hκ.trans hMκ
      exact h1.trans (mul_le_mul h2 hrow0 (norm_nonneg _) hM0)
    have h0_sq : ‖qTildeInv w‖ ^ 2 ≤ M ^ 2 * (x + β * y) ^ 2 := by
      have hnonneg : 0 ≤ M * (x + β * y) := by positivity
      nlinarith [norm_nonneg (qTildeInv w)]
    have hy_M : y ^ 2 ≤ M ^ 2 * y ^ 2 := by
      have hM_sq : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [sq_nonneg y]
    have hshear := two_by_two_shear_bound (x := x) (y := y) hβ
    calc ‖qTildeInv w‖ ^ 2 + y ^ 2
        ≤ M ^ 2 * (x + β * y) ^ 2 + M ^ 2 * y ^ 2 := add_le_add h0_sq hy_M
      _ = M ^ 2 * ((x + β * y) ^ 2 + y ^ 2) := by ring
      _ ≤ M ^ 2 * (s ^ 2 * (x ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left hshear (sq_nonneg M)
      _ = (M * s * ‖v‖) ^ 2 := by rw [← hv_sq]; ring
  nlinarith [norm_nonneg (upperUInv q_tilde α γ Xtilde qTildeInv v),
    mul_nonneg (mul_nonneg hM0 hs0) (norm_nonneg v)]

/-- **Theorem `thm:companion-kappa-bound` (General case `m + 1 ≥ 1`)**:
If `q̃(X) = q(X) / q0` is invertible with `‖q(X)⁻¹‖ ≤ κ` (equivalently `‖q̃(X)⁻¹‖ ≤ ‖q0‖ * κ`),
then `L = I - A_tilde ⊗ X_tilde` is invertible with `L⁻¹ = T⁻¹ ∘ U⁻¹` and
`‖L⁻¹‖ ≤ (∑_{r=0}^m γ^r) * max (‖q0‖ * κ) 1 * ((β + √(β^2 + 4)) / 2)`. -/
theorem companion_inv_norm_bound
    (q_tilde : Fin (m + 1) → ℂ) (q0 : ℂ) {α γ κ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ)
    {Xtilde qTildeInv : H →L[ℂ] H}
    (hX : ‖Xtilde‖ ≤ 1)
    (hright : (qTildeOp q_tilde α Xtilde).comp qTildeInv = 1)
    (hleft : qTildeInv.comp (qTildeOp q_tilde α Xtilde) = 1)
    (hκ : ‖qTildeInv‖ ≤ ‖q0‖ * κ) :
    let L := companionL q_tilde α γ Xtilde
    let LInv := (shiftTInv m γ Xtilde).comp (upperUInv q_tilde α γ Xtilde qTildeInv)
    L.comp LInv = 1 ∧
    LInv.comp L = 1 ∧
    ‖LInv‖ ≤
      (∑ r : Fin (m + 1), γ ^ r.val) *
      (max (‖q0‖ * κ) 1 *
        ((betaBound q_tilde α γ + Real.sqrt (betaBound q_tilde α γ ^ 2 + 4)) / 2)) := by
  intro L LInv
  have hfac : L = (upperU q_tilde α γ Xtilde).comp (shiftT m γ Xtilde) :=
    companionL_eq_upperU_comp_shiftT q_tilde α (ne_of_gt hγ) Xtilde
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [LInv]
    rw [hfac, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (shiftT m γ Xtilde),
      shiftT_comp_shiftTInv, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact upperU_comp_upperUInv q_tilde α γ Xtilde qTildeInv hright
  · dsimp only [LInv]
    rw [hfac, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (upperUInv q_tilde α γ Xtilde qTildeInv),
      upperUInv_comp_upperU q_tilde α γ Xtilde qTildeInv hleft,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact shiftTInv_comp_shiftT m γ Xtilde
  · dsimp only [LInv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul
      (norm_shiftTInv_le m (le_of_lt hγ) hX)
      (norm_upperUInv_le q_tilde hα hγ hX hκ)
      (norm_nonneg _)
      (Finset.sum_nonneg fun r _ => pow_nonneg (le_of_lt hγ) r.val)

/-- **Theorem `thm:companion-kappa-bound` (Degree-1 exact case `m = 0`)**:
For a degree-1 denominator (`BlockSpace 0 H`), `‖L⁻¹‖ ≤ ‖q0‖ * κ` directly without
the `max · 1` floor. -/
theorem companion_inv_norm_bound_deg1
    (q_tilde : Fin 1 → ℂ) (q0 : ℂ) {α γ κ : ℝ}
    (hγ : 0 < γ)
    {Xtilde qTildeInv : H →L[ℂ] H}
    (hright : (qTildeOp q_tilde α Xtilde).comp qTildeInv = 1)
    (hleft : qTildeInv.comp (qTildeOp q_tilde α Xtilde) = 1)
    (hκ : ‖qTildeInv‖ ≤ ‖q0‖ * κ) :
    let L := companionL q_tilde α γ Xtilde
    let LInv := (shiftTInv 0 γ Xtilde).comp (upperUInv q_tilde α γ Xtilde qTildeInv)
    L.comp LInv = 1 ∧
    LInv.comp L = 1 ∧
    ‖LInv‖ ≤ ‖q0‖ * κ := by
  intro L LInv
  have hfac : L = (upperU q_tilde α γ Xtilde).comp (shiftT 0 γ Xtilde) :=
    companionL_eq_upperU_comp_shiftT q_tilde α (ne_of_gt hγ) Xtilde
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [LInv]
    rw [hfac, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (shiftT 0 γ Xtilde),
      shiftT_comp_shiftTInv, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact upperU_comp_upperUInv q_tilde α γ Xtilde qTildeInv hright
  · dsimp only [LInv]
    rw [hfac, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (upperUInv q_tilde α γ Xtilde qTildeInv),
      upperUInv_comp_upperU q_tilde α γ Xtilde qTildeInv hleft,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact shiftTInv_comp_shiftT 0 γ Xtilde
  · have hκ0 : 0 ≤ ‖q0‖ * κ := le_trans (norm_nonneg _) hκ
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0 fun v => ?_
    have hv0 : ‖v‖ = ‖v 0‖ := by
      have hsq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by
        rw [norm_sq_blockSpace, Fin.sum_univ_one]
      nlinarith [norm_nonneg v, norm_nonneg (v 0)]
    have hLInv0 : LInv v 0 = qTildeInv (v 0) := by
      dsimp only [LInv]
      rw [ContinuousLinearMap.comp_apply, shiftTInv, blockCLM_apply, Fin.sum_univ_one]
      simp [upperUInv_apply_zero]
    have hLInv_norm : ‖LInv v‖ = ‖qTildeInv (v 0)‖ := by
      have hsq : ‖LInv v‖ ^ 2 = ‖qTildeInv (v 0)‖ ^ 2 := by
        rw [norm_sq_blockSpace, Fin.sum_univ_one, hLInv0]
      nlinarith [norm_nonneg (LInv v), norm_nonneg (qTildeInv (v 0))]
    rw [hLInv_norm, hv0]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))

end MainConstruction

end CompanionKappaBound
