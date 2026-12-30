import HMStrict

/-!
The endpoint b = 1 gives the quadratic generator (x - 1)². In contrast
to an interior parameter, its comparison is an identity for all pairs.
-/
namespace HMResidual

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

/-- For a positive definite reference, the Petz and maximal quadratic
    contrasts agree even when the states do not commute. -/
theorem quadratic_endpoint (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    petz hρ.isHermitian hσ.isHermitian 1 = maximal ρ σ 1 := by
  let U : Matrix ι ι ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hσ.isHermitian.eigenvectorUnitary
  let p := hρ.isHermitian.eigenvalues
  let q := hσ.isHermitian.eigenvalues
  let D := ρ - σ
  let L := σ⁻¹ * D
  have hu := mixed_spectral hρ.isHermitian
  have hv := mixed_spectral hσ.isHermitian
  have hD : Dᴴ = D := (hρ.isHermitian.sub hσ.isHermitian).eq
  have hML : σ * L = D := by
    change σ * (σ⁻¹ * D) = D
    rw [← Matrix.mul_assoc, σ.mul_nonsing_inv ((σ.isUnit_iff_isUnit_det).mp hσ.isUnit),
      Matrix.one_mul]
  have hLM : Lᴴ * σ = D := by
    have h := congrArg Matrix.conjTranspose hML
    rwa [conjTranspose_mul, hσ.isHermitian.eq, hD] at h
  have hDL : Lᴴ * D = D * L := by
    calc
      _ = Lᴴ * (σ * L) := by rw [hML]
      _ = D * L := by rw [← Matrix.mul_assoc, hLM]
  have hE := trace_energy (a := 0) (b := 1) L hu.1 hv.1 hu.2 hv.2
  rw [zero_smul, one_smul, zero_add] at hE
  have ht : trace (D * σ⁻¹ * D) =
      Complex.ofReal (energy 0 1 p q (Uᴴ * L * V) (Uᴴ * Lᴴ * V)) := by
    calc
      _ = trace (D * L) := congrArg Matrix.trace (Matrix.mul_assoc D σ⁻¹ D)
      _ = trace (σ * (L * Lᴴ)) := by
        rw [← Matrix.mul_assoc σ L Lᴴ, hML, trace_mul_comm D Lᴴ, hDL]
      _ = _ := hE
  have hv' : σ * V = V * diagonal (fun j ↦ (q j : ℂ)) := by
    have h : Vᴴ * σ = diagonal (fun j ↦ (q j : ℂ)) * Vᴴ := hv.1
    have t := congrArg Matrix.conjTranspose h
    have he : star (fun j ↦ (q j : ℂ)) = (fun j ↦ (q j : ℂ)) :=
      funext fun j ↦ Complex.conj_ofReal (q j)
    simpa only [conjTranspose_mul, hσ.isHermitian.eq, conjTranspose_conjTranspose,
      diagonal_conjTranspose, he] using t
  have hd : D = (0 : ℝ) • (ρ * L) + (1 : ℝ) • (Lᴴ * σ) := by
    rw [zero_smul, one_smul, zero_add, hLM]
  rw [petz_eq_contrast, sub_self]
  unfold maximal
  rw [sub_self, zero_smul, one_smul, zero_add, ht, Complex.ofReal_re]
  change contrast 0 1 p q (Uᴴ * D * V) = energy 0 1 p q (Uᴴ * L * V) (Uᴴ * Lᴴ * V)
  unfold contrast energy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hx : (Uᴴ * D * V) i j = (q j : ℂ) * (Uᴴ * Lᴴ * V) i j := by
    simpa only [zero_mul, one_mul, Complex.ofReal_zero, zero_add] using
      mixed_entry hu.1 hv' hd i j
  simp only [hx, zero_mul, one_mul, zero_add, map_mul, Complex.normSq_ofReal]
  rw [div_eq_iff (hσ.eigenvalues_pos j).ne']
  ring

end HMResidual
