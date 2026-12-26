-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Defs

/-!
# Pointwise Tensor, Spectral, and Yield-Criterion Bounds

Self-contained finite-dimensional linear-algebra inequalities for `3 × 3` symmetric stress
tensors under Tresca, von Mises, and Rankine yield criteria, together with the operator-norm
and contraction identities for the vacuum Maxwell stress tensor `T_M`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped RealInnerProductSpace

namespace MagnetStrength

lemma frobInner_comm (A B : Mat3) : frobInner A B = frobInner B A := by
  unfold frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma frobInner_add_left (A B C : Mat3) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobInner_sub_left (A B C : Mat3) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_add_right (A B C : Mat3) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma frobInner_smul_left (c : ℝ) (A B : Mat3) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma frobInner_smul_right (c : ℝ) (A B : Mat3) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

lemma frobInner_one_left (B : Mat3) : frobInner (1 : Mat3) B = Matrix.trace B := by
  simp [frobInner, Matrix.trace, Matrix.diag, Matrix.one_apply]

lemma frobInner_one_right (A : Mat3) : frobInner A (1 : Mat3) = Matrix.trace A := by
  rw [frobInner_comm, frobInner_one_left]

lemma frobNormSq_nonneg (A : Mat3) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma frobInner_devPart_of_trace_zero (A D : Mat3) (hD : Matrix.trace D = 0) :
    frobInner (devPart A) D = frobInner A D := by
  unfold devPart
  rw [frobInner_sub_left, frobInner_smul_left, frobInner_one_left, hD, mul_zero, sub_zero]

/-- Frobenius Cauchy–Schwarz inequality: `|A : B| ≤ √(‖A‖_F²) * √(‖B‖_F²)`. -/
lemma abs_frobInner_le (A B : Mat3) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hsq : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    let u : Fin 3 × Fin 3 → ℝ := fun p => A p.1 p.2
    let v : Fin 3 × Fin 3 → ℝ := fun p => B p.1 p.2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) u v
    have h1 : ∑ p : Fin 3 × Fin 3, u p * v p = frobInner A B := by
      simp [u, v, frobInner, Fintype.sum_prod_type]
    have h2 : ∑ p : Fin 3 × Fin 3, u p ^ 2 = frobNormSq A := by
      simp [u, frobNormSq, frobInner, Fintype.sum_prod_type, sq]
    have h3 : ∑ p : Fin 3 × Fin 3, v p ^ 2 = frobNormSq B := by
      simp [v, frobNormSq, frobInner, Fintype.sum_prod_type, sq]
    rwa [h1, h2, h3] at hcs
  have hA := frobNormSq_nonneg A
  have hB := frobNormSq_nonneg B
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt hsq

/-- Von Mises bound for any traceless symmetric `D`: `|σ : D| ≤ √(2/3) * σ_vM * √(‖D‖_F²)`. -/
lemma abs_frobInner_le_vonMises {A D : Mat3} (hD : Matrix.trace D = 0) :
    |frobInner A D| ≤ Real.sqrt (2 / 3 : ℝ) * vonMisesStress A * Real.sqrt (frobNormSq D) := by
  rw [← frobInner_devPart_of_trace_zero A D hD]
  have hcs := abs_frobInner_le (devPart A) D
  have hnonneg : 0 ≤ frobNormSq (devPart A) := frobNormSq_nonneg _
  have hvm : Real.sqrt (2 / 3 : ℝ) * vonMisesStress A = Real.sqrt (frobNormSq (devPart A)) := by
    unfold vonMisesStress
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), ← mul_assoc]
    norm_num
  rwa [hvm]

/-- For a symmetric `3 × 3` matrix `A`, `uᵀ A u` lies between the minimum and maximum eigenvalues. -/
lemma quadForm_self_bounds {A : Mat3} (hA : A.IsHermitian) (u : E3) (hu : ‖u‖ = 1) :
    (∃ i : Fin 3, hA.eigenvalues i ≤ quadForm A u u) ∧
    (∃ j : Fin 3, quadForm A u u ≤ hA.eigenvalues j) := by
  -- Use the orthonormal eigenvector basis `hA.eigenvectorBasis`.
  let b := hA.eigenvectorBasis
  let c : Fin 3 → ℝ := fun k => inner ℝ (b k) u
  have hsum_sq : ∑ k : Fin 3, c k ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right u
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [hu, one_pow] at h
    simpa [c, real_inner_comm] using h
  have hquad : quadForm A u u = ∑ k : Fin 3, hA.eigenvalues k * c k ^ 2 := by
    have hAu : inner ℝ u (WithLp.toLp 2 (A.mulVec u.ofLp)) = quadForm A u u := by
      simp [quadForm, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc,
        mul_comm, mul_left_comm]
    have hspec := hA.mulVec_eigenvectorBasis
    have hu_exp : u = ∑ k : Fin 3, c k • b k := (b.sum_repr' u).symm
    have hAu_exp : WithLp.toLp 2 (A.mulVec u.ofLp) =
        ∑ k : Fin 3, (hA.eigenvalues k * c k) • b k := by
      have h1 : u.ofLp = ∑ k : Fin 3, c k • (b k).ofLp := by
        simpa using congrArg WithLp.ofLp hu_exp
      rw [h1, Matrix.mulVec_sum]
      ext i
      change (∑ k : Fin 3, A.mulVec (c k • (b k).ofLp)) i =
        (∑ k : Fin 3, (hA.eigenvalues k * c k) • b k) i
      rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul]
      have hk := congrFun (hspec k) i
      simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hk ⊢
      rw [hk]
      ring
    rw [← hAu, hAu_exp, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, real_inner_comm]
    change hA.eigenvalues k * c k * c k = hA.eigenvalues k * c k ^ 2
    ring
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues hne
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues hne
  constructor
  · refine ⟨i, ?_⟩
    rw [hquad]
    calc hA.eigenvalues i = hA.eigenvalues i * ∑ k : Fin 3, c k ^ 2 := by rw [hsum_sq, mul_one]
      _ = ∑ k : Fin 3, hA.eigenvalues i * c k ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin 3, hA.eigenvalues k * c k ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi k (mem_univ k)) (sq_nonneg _)
  · refine ⟨j, ?_⟩
    rw [hquad]
    calc ∑ k : Fin 3, hA.eigenvalues k * c k ^ 2
        ≤ ∑ k : Fin 3, hA.eigenvalues j * c k ^ 2 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj k (mem_univ k)) (sq_nonneg _)
      _ = hA.eigenvalues j * ∑ k : Fin 3, c k ^ 2 := by rw [Finset.mul_sum]
      _ = hA.eigenvalues j := by rw [hsum_sq, mul_one]

/-- Under Tresca yield `σ₁ - σ₃ ≤ σY`, for any two unit vectors `u, v ∈ ℝ³`,
`uᵀ σ u - vᵀ σ v ≤ σY`. -/
lemma quadForm_sub_le_of_tresca {A : Mat3} {σY : ℝ} (hT : ObeysTresca A σY)
    {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    quadForm A u u - quadForm A v v ≤ σY := by
  obtain ⟨hA, hE⟩ := hT
  obtain ⟨_, j, hj⟩ := quadForm_self_bounds hA u hu
  obtain ⟨⟨i, hi⟩, _⟩ := quadForm_self_bounds hA v hv
  linarith [hE j i]

/-- Under Rankine tension `σ₁ ≤ σT`, for any unit vector `u ∈ ℝ³`, `uᵀ σ u ≤ σT`. -/
lemma quadForm_le_of_rankine {A : Mat3} {σT : ℝ} (hR : ObeysRankine A σT)
    {u : E3} (hu : ‖u‖ = 1) :
    quadForm A u u ≤ σT := by
  obtain ⟨hA, hE⟩ := hR
  obtain ⟨_, j, hj⟩ := quadForm_self_bounds hA u hu
  exact hj.trans (hE j)

/-- Symmetry of the vacuum Maxwell stress tensor. -/
lemma maxwellTensor_isHermitian (μ₀ : ℝ) (B : E3) : (maxwellTensor μ₀ B).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, maxwellTensor, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- Operator-norm bound on `T_M`: for all `a, b ∈ ℝ³`,
`|T_M : (a ⊗ b)| = |b · (T_M a)| ≤ (‖B‖² / (2 μ₀)) ‖a‖ ‖b‖` (Lemma 1 Step 2). -/
lemma abs_quadForm_maxwellTensor_le {μ₀ : ℝ} (hμ : 0 < μ₀) (B a b : E3) :
    |quadForm (maxwellTensor μ₀ B) a b| ≤ (‖B‖ ^ 2 / (2 * μ₀)) * ‖a‖ * ‖b‖ := by
  have hq : quadForm (maxwellTensor μ₀ B) a b =
      (1 / μ₀) * (inner ℝ a B * inner ℝ B b - (1 / 2 : ℝ) * ‖B‖ ^ 2 * inner ℝ a b) := by
    have hnorm : ‖B‖ ^ 2 = ∑ i : Fin 3, B i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simp only [quadForm, maxwellTensor, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three]
    rw [hnorm]
    simp only [Fin.sum_univ_three]
    norm_num
    ring
  rw [hq, abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
  have h2 : |inner ℝ a B * inner ℝ B b - (1 / 2 : ℝ) * ‖B‖ ^ 2 * inner ℝ a b| ≤
      (1 / 2 : ℝ) * ‖B‖ ^ 2 * ‖a‖ * ‖b‖ := by
    by_cases hB : B = 0
    · simp [hB]
    · have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
      -- Decompose `a = a_∥ + a_⊥`, `b = b_∥ + b_⊥` along `e = B / ‖B‖`.
      let e : E3 := (1 / ‖B‖) • B
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hBpos.ne']
      let aPar := inner ℝ a e
      let bPar := inner ℝ b e
      let aPerp := a - aPar • e
      let bPerp := b - bPar • e
      have ha_orth : inner ℝ aPerp e = 0 := by
        simp [aPerp, aPar, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
      have hb_orth : inner ℝ bPerp e = 0 := by
        simp [bPerp, bPar, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
      have ha_pyth : ‖a‖ ^ 2 = aPar ^ 2 + ‖aPerp‖ ^ 2 := by
        have h1 : a = aPar • e + aPerp := by simp [aPerp]
        have h2' : inner ℝ (aPar • e) aPerp = 0 := by
          rw [inner_smul_left, real_inner_comm, ha_orth, mul_zero]
        have := norm_add_sq_real (aPar • e) aPerp
        rw [← h1, h2', norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at this
        linarith
      have hb_pyth : ‖b‖ ^ 2 = bPar ^ 2 + ‖bPerp‖ ^ 2 := by
        have h1 : b = bPar • e + bPerp := by simp [bPerp]
        have h2' : inner ℝ (bPar • e) bPerp = 0 := by
          rw [inner_smul_left, real_inner_comm, hb_orth, mul_zero]
        have := norm_add_sq_real (bPar • e) bPerp
        rw [← h1, h2', norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at this
        linarith
      have hab : inner ℝ a b = aPar * bPar + inner ℝ aPerp bPerp := by
        have h1 : a = aPar • e + aPerp := by simp [aPerp]
        have h2' : b = bPar • e + bPerp := by simp [bPerp]
        calc inner ℝ a b = inner ℝ (aPar • e + aPerp) (bPar • e + bPerp) := by rw [← h1, ← h2']
          _ = aPar * bPar * inner ℝ e e + aPar * inner ℝ e bPerp +
              bPar * inner ℝ aPerp e + inner ℝ aPerp bPerp := by
            simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]; ring
          _ = aPar * bPar + inner ℝ aPerp bPerp := by
            rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one]
            have hbe : inner ℝ e bPerp = 0 := by rw [real_inner_comm]; exact hb_orth
            rw [hbe, ha_orth]
            ring
      have haB : inner ℝ a B = ‖B‖ * aPar := by
        simp [aPar, e, inner_smul_right]
        field_simp [hBpos.ne']
      have hBb : inner ℝ B b = ‖B‖ * bPar := by
        rw [real_inner_comm]
        simp [bPar, e, inner_smul_right]
        field_simp [hBpos.ne']
      have hval : inner ℝ a B * inner ℝ B b - (1 / 2 : ℝ) * ‖B‖ ^ 2 * inner ℝ a b =
          (1 / 2 : ℝ) * ‖B‖ ^ 2 * (aPar * bPar - inner ℝ aPerp bPerp) := by
        rw [haB, hBb, hab]; ring
      rw [hval, abs_mul, abs_of_nonneg (by positivity)]
      have hcs1 : |aPar * bPar - inner ℝ aPerp bPerp| ≤ |aPar| * |bPar| + ‖aPerp‖ * ‖bPerp‖ := by
        calc |aPar * bPar - inner ℝ aPerp bPerp|
            ≤ |aPar * bPar| + |inner ℝ aPerp bPerp| := abs_sub _ _
          _ ≤ |aPar| * |bPar| + ‖aPerp‖ * ‖bPerp‖ := by
              rw [abs_mul]; gcongr; exact abs_real_inner_le_norm aPerp bPerp
      have hcs2 : (|aPar| * |bPar| + ‖aPerp‖ * ‖bPerp‖) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
        rw [ha_pyth, hb_pyth]
        have : 0 ≤ (|aPar| * ‖bPerp‖ - ‖aPerp‖ * |bPar|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs aPar, sq_abs bPar]
      have hcs3 : |aPar| * |bPar| + ‖aPerp‖ * ‖bPerp‖ ≤ ‖a‖ * ‖b‖ := by
        have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
        exact le_of_sq_le_sq (by simpa [mul_pow] using hcs2) hnn
      have hfin := hcs1.trans hcs3
      nlinarith [sq_nonneg ‖B‖]
  calc (1 / μ₀) * |inner ℝ a B * inner ℝ B b - (1 / 2 : ℝ) * ‖B‖ ^ 2 * inner ℝ a b|
      ≤ (1 / μ₀) * ((1 / 2 : ℝ) * ‖B‖ ^ 2 * ‖a‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (‖B‖ ^ 2 / (2 * μ₀)) * ‖a‖ * ‖b‖ := by ring

/-- Exact Frobenius norm bound `‖T_M‖_F² = (3/4) (‖B‖² / μ₀)²`, so `√(‖T_M‖_F²) ≤ ‖B‖² / μ₀`. -/
lemma frobNormSq_maxwellTensor (μ₀ : ℝ) (B : E3) :
    frobNormSq (maxwellTensor μ₀ B) = (3 / 4 : ℝ) * (‖B‖ ^ 2 / μ₀) ^ 2 := by
  have hnorm : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [frobNormSq, frobInner, maxwellTensor, Matrix.of_apply, Fin.sum_univ_three]
  rw [hnorm]
  norm_num
  ring

end MagnetStrength
