import HMComparison

/-!
Compression of two positive semidefinite matrices onto the support of their sum
or onto the support of a dominating second matrix. The index set can be empty.
-/

open Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace HMResidual

variable {ι κ : Type*} [Fintype ι] {ρ σ A : Matrix ι ι ℂ}

/-- Matrix in the coordinates given by the columns of U. -/
def compress (U : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Uᴴ * A * U

theorem compress_psd (U : Matrix ι κ ℂ) (hA : A.PosSemidef) :
    (compress U A).PosSemidef := hA.conjTranspose_mul_mul_same U

theorem compress_add (U : Matrix ι κ ℂ) (ρ σ : Matrix ι ι ℂ) :
    compress U (ρ + σ) = compress U ρ + compress U σ := by
  simp only [compress, Matrix.mul_add, Matrix.add_mul]

variable [Fintype κ]

theorem compress_product (U : Matrix ι κ ℂ) (hσ : U * Uᴴ * σ = σ) :
    compress U ρ * compress U σ = compress U (ρ * σ) := by
  unfold compress
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc (U * Uᴴ), hσ]

theorem compress_commute_iff (U : Matrix ι κ ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hp : U * Uᴴ * ρ = ρ) (hq : U * Uᴴ * σ = σ) :
    compress U ρ * compress U σ = compress U σ * compress U ρ ↔ ρ * σ = σ * ρ := by
  rw [compress_product U hq, compress_product U hp]
  have hp' : ρ * (U * Uᴴ) = ρ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hρ.eq] using
      congrArg Matrix.conjTranspose hp
  have hq' : σ * (U * Uᴴ) = σ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hσ.eq] using
      congrArg Matrix.conjTranspose hq
  constructor
  · intro h
    have e := congrArg (fun B ↦ U * B * Uᴴ) h
    simp only [compress, Matrix.mul_assoc, hq', hp'] at e
    rwa [← Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc (U * Uᴴ),
      ← Matrix.mul_assoc (U * Uᴴ), hp, hq] at e
  · intro h
    rw [h]

theorem projector_of_kernel (U : Matrix ι κ ℂ) (hA : A.IsHermitian)
    (hρ : ρ.IsHermitian) (hp : U * Uᴴ * A = A)
    (hk : ∀ x : ι → ℂ, A *ᵥ x = 0 → ρ *ᵥ x = 0) : U * Uᴴ * ρ = ρ := by
  have hp' : A * (U * Uᴴ) = A := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq] using
      congrArg Matrix.conjTranspose hp
  have h : ρ * (U * Uᴴ) = ρ := by
    apply ext_iff_mulVec.mpr
    intro x
    have e := hk ((U * Uᴴ) *ᵥ x - x) (by rw [mulVec_sub, mulVec_mulVec, hp', sub_self])
    rwa [mulVec_sub, mulVec_mulVec, sub_eq_zero] at e
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hρ.eq] using
    congrArg Matrix.conjTranspose h

theorem sum_kernel_split (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (x : ι → ℂ) (hx : (ρ + σ) *ᵥ x = 0) : ρ *ᵥ x = 0 ∧ σ *ᵥ x = 0 := by
  have h := congrArg (fun y ↦ star x ⬝ᵥ y) hx
  simp only [add_mulVec, dotProduct_add, dotProduct_zero] at h
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (hρ.dotProduct_mulVec_nonneg x)
    (hσ.dotProduct_mulVec_nonneg x)).mp h
  exact ⟨hρ.dotProduct_mulVec_zero_iff.mp h₁, hσ.dotProduct_mulVec_zero_iff.mp h₂⟩

variable [DecidableEq ι]

/-- Retain exactly the eigenvectors with positive eigenvalues. -/
abbrev PositiveIndex (hA : A.PosSemidef) := {i : ι // 0 < hA.isHermitian.eigenvalues i}

def supportFrame (hA : A.PosSemidef) : Matrix ι (PositiveIndex hA) ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ).submatrix id Subtype.val

theorem supportFrame_gram (hA : A.PosSemidef) :
    (supportFrame hA)ᴴ * supportFrame hA = 1 := by
  let W : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  apply Matrix.ext
  intro i j
  change (Wᴴ * W) i.val j.val = _
  rw [hW, Matrix.one_apply, Matrix.one_apply]
  simp only [Subtype.val_injective.eq_iff]

theorem supportFrame_posDef (hA : A.PosSemidef) :
    (compress (supportFrame hA) A).PosDef := by
  let W : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let r := hA.isHermitian.eigenvalues
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hD : Wᴴ * A = diagonal (fun i ↦ (r i : ℂ)) * Wᴴ := (mixed_spectral hA.isHermitian).1
  have he : compress (supportFrame hA) A =
      diagonal (fun i : PositiveIndex hA ↦ (r i.val : ℂ)) := by
    apply Matrix.ext
    intro i j
    change (Wᴴ * A * W) i.val j.val = _
    rw [hD, Matrix.mul_assoc, hW, Matrix.mul_one, diagonal_apply, diagonal_apply]
    simp only [Subtype.val_injective.eq_iff]
  rw [he]
  exact PosDef.diagonal (fun i ↦ Complex.zero_lt_real.mpr i.property)

theorem supportFrame_fixes (hA : A.PosSemidef) :
    supportFrame hA * (supportFrame hA)ᴴ * A = A := by
  let W : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let r := hA.isHermitian.eigenvalues
  have hW : W * Wᴴ = 1 := (mixed_spectral hA.isHermitian).2
  have hD : Wᴴ * A = diagonal (fun i ↦ (r i : ℂ)) * Wᴴ := (mixed_spectral hA.isHermitian).1
  rw [Matrix.mul_assoc]
  calc
    _ = W * (Wᴴ * A) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_of_injective (Subtype.val : PositiveIndex hA → ι)
        Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
      intro k hk
      have hz : r k = 0 := le_antisymm (le_of_not_gt fun h ↦ hk ⟨⟨k,h⟩,rfl⟩)
        (hA.eigenvalues_nonneg k)
      rw [hD, diagonal_mul, hz, Complex.ofReal_zero, zero_mul, mul_zero]
    _ = A := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- The dropped vectors are exactly the kernel of A. -/
theorem supportFrame_kernel (hA : A.PosSemidef) (x : ι → ℂ) :
    A *ᵥ x = 0 ↔ (supportFrame hA)ᴴ *ᵥ x = 0 := by
  let U := supportFrame hA
  have hp : A * (U * Uᴴ) = A := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hA.isHermitian.eq] using
      congrArg Matrix.conjTranspose (supportFrame_fixes hA)
  constructor
  · intro hx
    apply (supportFrame_posDef hA).mulVec_injective
    change (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ x) = (Uᴴ * A * U) *ᵥ 0
    rw [mulVec_mulVec, Matrix.mul_assoc (Uᴴ * A), Matrix.mul_assoc Uᴴ A, hp,
      ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]
  · intro hx
    change Uᴴ *ᵥ x = 0 at hx
    calc
      _ = (A * (U * Uᴴ)) *ᵥ x := by rw [hp]
      _ = 0 := by rw [← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]

/-- The range of the frame is precisely the orthogonal complement of the kernel. -/
theorem supportFrame_range (hA : A.PosSemidef) (x : ι → ℂ) :
    (∃ y, supportFrame hA *ᵥ y = x) ↔ ∀ z, A *ᵥ z = 0 → star x ⬝ᵥ z = 0 := by
  let U := supportFrame hA
  have orth (y : PositiveIndex hA → ℂ) (z : ι → ℂ) (hz : A *ᵥ z = 0) :
      star (U *ᵥ y) ⬝ᵥ z = 0 := by
    have hu : Uᴴ *ᵥ z = 0 := (supportFrame_kernel hA z).mp hz
    rw [star_mulVec, ← dotProduct_mulVec, hu, dotProduct_zero]
  constructor
  · rintro ⟨y,rfl⟩
    exact orth y
  · intro h
    let y := Uᴴ *ᵥ x
    have hg : Uᴴ * U = 1 := supportFrame_gram hA
    have hz : A *ᵥ (x - U *ᵥ y) = 0 := by
      apply (supportFrame_kernel hA _).mpr
      change Uᴴ *ᵥ (x - U *ᵥ y) = 0
      rw [mulVec_sub, mulVec_mulVec, hg, one_mulVec]
      exact sub_self y
    refine ⟨y, Eq.symm (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp ?_))⟩
    change star (x - U *ᵥ y) ⬝ᵥ (x - U *ᵥ y) = 0
    rw [star_sub, sub_dotProduct, h _ hz, orth y _ hz, sub_self]

/-- Commutation can be tested after deleting the common nullspace. -/
theorem joint_compress_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    let U := supportFrame (hρ.add hσ)
    compress U ρ * compress U σ = compress U σ * compress U ρ ↔ ρ * σ = σ * ρ := by
  intro U
  have hp := supportFrame_fixes (hρ.add hσ)
  exact compress_commute_iff U hρ.isHermitian hσ.isHermitian
    (projector_of_kernel U (hρ.add hσ).isHermitian hρ.isHermitian hp
      (fun x hx ↦ (sum_kernel_split hρ hσ x hx).1))
    (projector_of_kernel U (hρ.add hσ).isHermitian hσ.isHermitian hp
      (fun x hx ↦ (sum_kernel_split hρ hσ x hx).2))

/-- The restricted pair has positive definite sum. -/
theorem joint_compress_posDef (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    let U := supportFrame (hρ.add hσ)
    (compress U ρ + compress U σ).PosDef := by
  intro U
  rw [← compress_add]
  exact supportFrame_posDef (hρ.add hσ)

/-- No ambient invertibility or common-kernel condition. Both values are
evaluated on the support of the sum, as in the definition for singular states. -/
theorem joint_support_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) :
    let U := supportFrame (hρ.add hσ)
    maximal (compress U ρ) (compress U σ) b =
      petz (compress_psd U hρ).isHermitian (compress_psd U hσ).isHermitian b ↔
      ρ * σ = σ * ρ := by
  intro U
  have hs := (KernelEquality.joint_sum_posdef_iff (compress_psd U hρ)
    (compress_psd U hσ)).mp (joint_compress_posDef hρ hσ)
  exact (joint_iff (compress_psd U hρ) (compress_psd U hσ) hb hb' hs).trans
    (joint_compress_iff hρ hσ)

theorem joint_support_strict (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hc : ρ * σ ≠ σ * ρ) :
    let U := supportFrame (hρ.add hσ)
    petz (compress_psd U hρ).isHermitian (compress_psd U hσ).isHermitian b <
      maximal (compress U ρ) (compress U σ) b := by
  intro U
  exact strict_joint (compress_psd U hρ) (compress_psd U hσ) hb hb'
    (KernelEquality.joint_invertible (compress_psd U hρ) (compress_psd U hσ)
      (joint_compress_posDef hρ hσ) hb hb')
    (fun h ↦ hc ((joint_compress_iff hρ hσ).mp h))

variable {f : ℝ → ℝ} {μ : Measure (Set.Ioo (0 : ℝ) 1)} {a c d : ℝ}

/-- The support inclusion is expressed by the reverse kernel inclusion.
The function is assumed to have the positive integral representation. -/
theorem comparison_on_support (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : ∀ x : ι → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0)
    (hf : represented f μ a c d) :
    let U := supportFrame hσ
    let S := standardValue (compress_psd U hρ).isHermitian
      (supportFrame_posDef hσ).isHermitian f
    let M := canonicalValue (compress_psd U hρ) (supportFrame_posDef hσ) f
    S ≤ M ∧ (S = M ↔ ρ * σ = σ * ρ ∨ quadraticOnHalfLine f) := by
  intro U S M
  have hp := supportFrame_fixes hσ
  have hu := compress_commute_iff U hρ.isHermitian hσ.isHermitian
    (projector_of_kernel U hσ.isHermitian hρ.isHermitian hp hs) hp
  exact ⟨comparison (compress_psd U hρ) (supportFrame_posDef hσ) hf,
    (comparison_iff (compress_psd U hρ) (supportFrame_posDef hσ) hf).trans
      (or_congr hu Iff.rfl)⟩

end HMResidual
