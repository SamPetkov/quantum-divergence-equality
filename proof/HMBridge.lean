import HMResidual
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel

/-!
The mixed-basis residual in the actual finite-dimensional resolvent kernel.
Here σ is positive definite on its support, while ρ may have zero eigenvalues.
-/
noncomputable section
namespace HMResidual

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ σ U V : Matrix ι ι ℂ} {p q : ι → ℝ} {a b : ℝ}

theorem mixed_entry {D L : Matrix ι ι ℂ}
    (hu : Uᴴ * ρ = diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    (hv : σ * V = V * diagonal (fun j ↦ (q j : ℂ)))
    (hs : D = a • (ρ * L) + b • (Lᴴ * σ)) (i j : ι) :
    (Uᴴ * D * V) i j =
      ↑(a * p i) * (Uᴴ * L * V) i j + ↑(b * q j) * (Uᴴ * Lᴴ * V) i j := by
  have h₁ : Uᴴ * (ρ * L) * V = diagonal (fun t ↦ (p t : ℂ)) * (Uᴴ * L * V) := by
    rw [← Matrix.mul_assoc Uᴴ ρ L, hu]
    simp only [Matrix.mul_assoc]
  have h₂ : Uᴴ * (Lᴴ * σ) * V = Uᴴ * Lᴴ * V * diagonal (fun t ↦ (q t : ℂ)) := by
    rw [Matrix.mul_assoc Uᴴ (Lᴴ * σ) V, Matrix.mul_assoc Lᴴ σ V, hv]
    simp only [Matrix.mul_assoc]
  rw [hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, h₁, h₂]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul,
    diagonal_mul, mul_diagonal]
  ring

theorem undo_mixed {K : Matrix ι ι ℂ}
    (hu : Uᴴ * ρ = diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    (hv : σ * V = V * diagonal (fun j ↦ (q j : ℂ)))
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (hz : diagonal (fun i ↦ (p i : ℂ)) * (Uᴴ * K * V) *
      diagonal (fun j ↦ (q j : ℂ)) = 0) : ρ * K * σ = 0 := by
  have h₁ : Uᴴ * (ρ * K * σ) * V = 0 := by
    rw [← hz, ← Matrix.mul_assoc Uᴴ (ρ * K) σ, ← Matrix.mul_assoc Uᴴ ρ K, hu]
    simp only [Matrix.mul_assoc, hv]
  calc
    ρ * K * σ = U * (Uᴴ * (ρ * K * σ) * V) * Vᴴ := by
      rw [← Matrix.mul_assoc U _ V, ← Matrix.mul_assoc U Uᴴ _, hU, Matrix.one_mul,
        Matrix.mul_assoc _ V Vᴴ, hV, Matrix.mul_one]
    _ = 0 := by rw [h₁, Matrix.mul_zero, Matrix.zero_mul]

theorem trace_left (L : Matrix ι ι ℂ)
    (hu : Uᴴ * ρ = diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    trace (ρ * (L * Lᴴ)) =
      Complex.ofReal (∑ i, ∑ j, p i * Complex.normSq ((Uᴴ * L * V) i j)) := by
  let W := Uᴴ * L * V
  have he : trace (ρ * (L * Lᴴ)) =
      trace ((Uᴴ * ρ * L * V) * (Uᴴ * L * V)ᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul,
        ← Matrix.mul_assoc L Lᴴ U, ← Matrix.mul_assoc ρ _ U,
        ← Matrix.mul_assoc Uᴴ _ U, trace_mul_comm _ U, ← Matrix.mul_assoc U Uᴴ, hU,
        Matrix.one_mul]
  have hw : Uᴴ * ρ * L * V = diagonal (fun i ↦ (p i : ℂ)) * W := by
    rw [hu]
    simp only [W, Matrix.mul_assoc]
  rw [he, hw, Matrix.trace, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (diagonal (fun t ↦ (p t : ℂ)) * W) i j * Wᴴ j i =
    Complex.ofReal (p i * Complex.normSq (W i j))
  rw [diagonal_mul, conjTranspose_apply, Complex.star_def, Complex.ofReal_mul,
    ← Complex.mul_conj, mul_assoc]

theorem trace_energy (L : Matrix ι ι ℂ)
    (hu : Uᴴ * ρ = diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    (hv : Vᴴ * σ = diagonal (fun j ↦ (q j : ℂ)) * Vᴴ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    trace ((a • ρ + b • σ) * (L * Lᴴ)) =
      Complex.ofReal (energy a b p q (Uᴴ * L * V) (Uᴴ * Lᴴ * V)) := by
  have h₂ : trace (σ * (L * Lᴴ)) =
      Complex.ofReal (∑ i, ∑ j, q j * Complex.normSq ((Uᴴ * Lᴴ * V) i j)) := by
    have hk : Uᴴ * Lᴴ * V = (Vᴴ * L * U)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_left L hv hV hU, Finset.sum_comm, hk]
    simp only [conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul,
    trace_smul, trace_left L hu hU hV, h₂]
  simp only [energy, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.ofReal_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- Resolvent equality expressed with the trace formula for the maximal kernel
    and the spectral formula for the standard kernel. -/
theorem kernel_gap_and_equality
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hu : Uᴴ * ρ = diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    (hv : Vᴴ * σ = diagonal (fun j ↦ (q j : ℂ)) * Vᴴ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j)
    (hb : 0 < b) (hb' : b < 1) (hinv : IsUnit ((1 - b) • ρ + b • σ)) :
    let M := (1 - b) • ρ + b • σ
    let D := ρ - σ
    let L := M⁻¹ * D
    contrast (1-b) b p q (Uᴴ * D * V) ≤ (trace (D * M⁻¹ * D)).re ∧
      ((trace (D * M⁻¹ * D)).re = contrast (1-b) b p q (Uᴴ * D * V) →
        ρ * (L - Lᴴ) * σ = 0) := by
  intro M D L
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
  constructor
  · rw [← sub_nonneg, sum_gap ha hb hp hq hend]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos ha hb).le (hp i)) (hq j).le)
        (Complex.normSq_nonneg _))
      (add_nonneg (mul_nonneg ha.le (hp i)) (mul_pos hb (hq j)).le)
  · intro heq
    have hz := weighted_zero ha hb hp hq hend heq
    apply undo_mixed hu hv' hU hV
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using hz

end HMResidual
