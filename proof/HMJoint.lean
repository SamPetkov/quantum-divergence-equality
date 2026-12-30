import HMStrict
import JointSupport

/-! The two states may both have kernels. Work on their joint support.
At a doubly null mixed entry Lean's division returns zero, the continuous
value of the scalar contrast there. -/
noncomputable section
namespace HMResidual

open Matrix
open scoped ComplexOrder

theorem entry_gap_joint {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (l k : ℂ) :
    a * p * Complex.normSq l + b * q * Complex.normSq k -
      Complex.normSq (↑(a * p) * l + ↑(b * q) * k) / (a * p + b * q) =
      a * b * p * q * Complex.normSq (l - k) / (a * p + b * q) := by
  by_cases hq0 : q = 0
  · by_cases hp0 : p = 0
    · simp [hp0, hq0]
    · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have h := entry_gap hb ha hq hp' k l
      rw [hq0] at h ⊢
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, zero_add, add_zero, zero_div] using h
  · exact entry_gap ha hb hp (lt_of_le_of_ne hq (Ne.symm hq0)) l k

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ U V : Matrix ι ι ℂ}
  {l k d : Matrix ι ι ℂ} {a b : ℝ} {p q : ι → ℝ}

theorem joint_criterion (ha : 0 < a) (hb : 0 < b) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j)
    (hd : ∀ i j, d i j = ↑(a * p i) * l i j + ↑(b * q j) * k i j) :
    contrast a b p q d ≤ energy a b p q l k ∧
      (energy a b p q l k = contrast a b p q d →
        diagonal (fun i ↦ (p i : ℂ)) * (l - k) * diagonal (fun j ↦ (q j : ℂ)) = 0) ∧
      (l = k → energy a b p q l k = contrast a b p q d) := by
  let R (i j : ι) := a * b * p i * q j * Complex.normSq (l i j - k i j) /
    (a * p i + b * q j)
  have hr (i j : ι) : 0 ≤ R i j :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos ha hb).le (hp i)) (hq j))
        (Complex.normSq_nonneg _))
      (add_nonneg (mul_nonneg ha.le (hp i)) (mul_nonneg hb.le (hq j)))
  have gap : energy a b p q l k - contrast a b p q d = ∑ i, ∑ j, R i j := by
    unfold energy contrast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hd i j]
    exact entry_gap_joint ha hb (hp i) (hq j) _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_nonneg, gap]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hr i j
  · intro he
    have hg := gap.symm.trans (sub_eq_zero.mpr he)
    ext i j : 1
    rw [mul_diagonal, diagonal_mul, Matrix.sub_apply, Matrix.zero_apply]
    by_cases pi : p i = 0
    · simp [pi]
    by_cases qj : q j = 0
    · simp [qj]
    have hi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm pi)
    have hj : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm qj)
    have hc : (∑ t, R i t) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ ↦ Finset.sum_nonneg (fun t _ ↦ hr s t))).mp hg i (Finset.mem_univ _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hr i t)).mp hc j
      (Finset.mem_univ _)
    have hn := add_pos (mul_pos ha hi) (mul_pos hb hj)
    have hp' := mul_pos (mul_pos (mul_pos ha hb) hi) hj
    unfold R at h0
    rw [div_eq_zero_iff] at h0
    have hz := Complex.normSq_eq_zero.mp
      ((mul_eq_zero.mp (h0.resolve_right hn.ne')).resolve_left hp'.ne')
    rw [hz, mul_zero, zero_mul]
  · intro h
    apply sub_eq_zero.mp
    rw [gap]
    simp [R, h]

/-- Resolvent equality expressed with the trace formula for the maximal kernel
    and the spectral formula for the standard kernel. -/
theorem joint_gap_and_equality
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hu : Uᴴ * ρ = diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    (hv : Vᴴ * σ = diagonal (fun j ↦ (q j : ℂ)) * Vᴴ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hb : 0 < b) (hb' : b < 1) (hinv : IsUnit ((1 - b) • ρ + b • σ)) :
    let M := (1 - b) • ρ + b • σ
    let D := ρ - σ
    contrast (1-b) b p q (Uᴴ * D * V) ≤ (trace (D * M⁻¹ * D)).re ∧
      ((trace (D * M⁻¹ * D)).re = contrast (1-b) b p q (Uᴴ * D * V) ↔
        ρ * σ = σ * ρ) := by
  intro M D
  let L := M⁻¹ * D
  have hM : M.IsHermitian :=
    (hρ.smul (show IsSelfAdjoint (1 - b) from by simp [IsSelfAdjoint])).add
      (hσ.smul (show IsSelfAdjoint b from by simp [IsSelfAdjoint]))
  have hD : Dᴴ = D := (hρ.sub hσ).eq
  have hML : M * L = D := by
    have hu' := (M.isUnit_iff_isUnit_det).mp hinv
    change M * (M⁻¹ * D) = D
    rw [← Matrix.mul_assoc, M.mul_nonsing_inv hu', Matrix.one_mul]
  have hLM : Lᴴ * M = D := by
    have h := congrArg Matrix.conjTranspose hML
    rwa [conjTranspose_mul, hM.eq, hD] at h
  have hDL : Lᴴ * D = D * L := by
    calc
      _ = Lᴴ * (M * L) := by rw [hML]
      _ = D * L := by rw [← Matrix.mul_assoc, hLM]
  have hSL : σ * L = Lᴴ * σ := by
    have hs : σ = M - (1 - b) • D := by
      dsimp only [M, D]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hs, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hML,
      hLM, hDL]
  have he' : D = (1 - b) • (ρ * L) + b • (Lᴴ * σ) := by
    have hel := hML.symm
    dsimp only [M] at hel
    rwa [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hSL] at hel
  have hv' : σ * V = V * diagonal (fun j ↦ (q j : ℂ)) := by
    have t := congrArg Matrix.conjTranspose hv
    have starq : star (fun j ↦ (q j : ℂ)) = (fun j ↦ (q j : ℂ)) :=
      funext fun j ↦ Complex.conj_ofReal (q j)
    simpa only [conjTranspose_mul, hσ.eq, conjTranspose_conjTranspose,
      diagonal_conjTranspose, starq] using t
  have ht : trace (D * M⁻¹ * D) =
      Complex.ofReal (energy (1-b) b p q (Uᴴ * L * V) (Uᴴ * Lᴴ * V)) := by
    calc
      _ = trace (D * L) := congrArg Matrix.trace (Matrix.mul_assoc D M⁻¹ D)
      _ = trace (M * (L * Lᴴ)) := by
        rw [← Matrix.mul_assoc M L Lᴴ, hML, trace_mul_comm D Lᴴ, hDL]
      _ = _ := trace_energy L hu hv hU hV
  rw [ht, Complex.ofReal_re]
  have ha := sub_pos.mpr hb'
  have hend := mixed_entry hu hv' he'
  have hc := joint_criterion ha hb hp hq hend
  refine ⟨hc.1, ?_, ?_⟩
  · intro heq
    apply (KernelEquality.skew_zero_iff hρ hσ b hinv).mp
    change ρ * (L - Lᴴ) * σ = 0
    apply undo_mixed hu hv' hU hV
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using hc.2.1 heq
  · intro hcomm
    have hc' : D * M - M * D = ρ * σ - σ * ρ := by
      simpa only [Matrix.mul_one] using KernelEquality.blend_identity ρ σ 1 b
    have hDM : D * M = M * D := sub_eq_zero.mp (hc'.trans (sub_eq_zero.mpr hcomm))
    have hL : L = Lᴴ := by
      have u : IsUnit M := hinv
      apply u.mul_right_inj.mp
      apply u.mul_left_inj.mp
      rw [hML, hDM, Matrix.mul_assoc M Lᴴ M, hLM]
    exact hc.2.2 (by rw [← hL])

/-- Strict comparison on the joint support of two positive semidefinite states. -/
theorem strict_joint (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hinv : IsUnit ((1-b) • ρ + b • σ))
    (hne : ρ * σ ≠ σ * ρ) :
    petz hρ.isHermitian hσ.isHermitian b < maximal ρ σ b := by
  have hu := mixed_spectral hρ.isHermitian
  have hv := mixed_spectral hσ.isHermitian
  have hg := joint_gap_and_equality hρ.isHermitian hσ.isHermitian hu.1 hv.1 hu.2 hv.2
    hρ.eigenvalues_nonneg hσ.eigenvalues_nonneg hb hb' hinv
  rw [petz_eq_contrast]
  apply lt_of_le_of_ne hg.1
  intro heq
  exact hne (hg.2.mp heq.symm)

/-- Equality at a single interior kernel detects commutation, even if both
    states are singular, provided their common kernel is trivial. -/
theorem joint_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1)
    (hs : ∀ x : ι → ℂ, ρ *ᵥ x = 0 → σ *ᵥ x = 0 → x = 0) :
    maximal ρ σ b = petz hρ.isHermitian hσ.isHermitian b ↔ ρ * σ = σ * ρ := by
  have hu := mixed_spectral hρ.isHermitian
  have hv := mixed_spectral hσ.isHermitian
  have hinv := KernelEquality.joint_invertible hρ hσ
    ((KernelEquality.joint_sum_posdef_iff hρ hσ).mpr hs) hb hb'
  rw [petz_eq_contrast]
  exact (joint_gap_and_equality hρ.isHermitian hσ.isHermitian hu.1 hv.1 hu.2 hv.2
    hρ.eigenvalues_nonneg hσ.eigenvalues_nonneg hb hb' hinv).2

end HMResidual
