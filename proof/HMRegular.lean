import HMTheorem
import HMFatou
import HMMaxLimit
import HMPetzLimit

/-! Regularization for positive semidefinite pairs on the support of their sum.
Assume finite limits of the two regularized divergences. For a noncommuting
pair the gap at each interior kernel stays bounded away from zero eventually.
No uniform lower bound over the representing measure is needed. -/
noncomputable section
namespace HMResidual
open Matrix Filter MeasureTheory Topology
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
  {f : ℝ → ℝ} {μ : Measure (Set.Ioo (0 : ℝ) 1)} {a c d s m : ℝ}
  {e : ℕ → ℝ}

omit [Fintype ι] in
theorem shift_pos (hρ : ρ.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (ρ + t • (1 : Matrix ι ι ℂ)).PosDef :=
  PosDef.posSemidef_add hρ (PosDef.one.smul ht)

theorem integral_gap (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hf : represented f μ a c d) :
    let G := fun b : Set.Ioo (0 : ℝ) 1 ↦ maximal ρ σ b - petz hρ.isHermitian hσ.isHermitian b
    Integrable G μ ∧ (∫ b, G b ∂μ) =
      traceValue hρ hσ f - standardValue hρ.isHermitian hσ.isHermitian f := by
  obtain ⟨hB,hr,hs,hp⟩ := (simultaneous_congruence hρ hσ).choose_spec.choose_spec
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spectral_reduction hρ hσ hf hB hr hs hp
  refine ⟨h₂.sub h₁, ?_⟩
  rw [← canonical_eq_trace]
  unfold canonicalValue
  rw [integral_sub h₂ h₁, h₃, h₄, add_sub_add_left_eq_sub]

/-- Finiteness is stated as the existence of two real limits, along the same
positive sequence. This avoids assigning a value to infinity minus infinity. -/
def finiteLimits (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (f : ℝ → ℝ)
    (he : ∀ n : ℕ, 0 < e n) (s m : ℝ) : Prop :=
  Tendsto (fun n ↦ standardValue (shift_pos hρ (he n)).isHermitian
      (shift_pos hσ (he n)).isHermitian f) atTop (𝓝 s) ∧
  Tendsto (fun n ↦ traceValue (shift_pos hρ (he n)).posSemidef
      (shift_pos hσ (he n)) f) atTop (𝓝 m)

theorem finite_joint (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : (ρ + σ).PosDef) (hf : represented f μ a c d)
    (he : ∀ n : ℕ, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hlim : finiteLimits hρ hσ f he s m) :
    s ≤ m ∧ (s = m ↔ ρ * σ = σ * ρ ∨ quadraticOnHalfLine f) := by
  obtain ⟨hl,hu⟩ := hlim
  by_cases hc : ρ * σ = σ * ρ ∨ quadraticOnHalfLine f
  · have eq (n : ℕ) := (trace_comparison_iff (shift_pos hρ (he n)).posSemidef
        (shift_pos hσ (he n)) hf).mpr
        (hc.imp_left (regularized_commute_iff ρ σ (e n)).mpr)
    have hsm := tendsto_nhds_unique_of_eventuallyEq hl hu (Eventually.of_forall eq)
    exact ⟨hsm.le, iff_of_true hsm hc⟩
  have hn : ρ * σ ≠ σ * ρ := fun h ↦ hc (.inl h)
  have hm : μ ≠ 0 := fun h ↦ hc (.inr ⟨a,c,d,polynomial_of_zero_measure hf h⟩)
  let G := fun (n : ℕ) (b : Set.Ioo (0 : ℝ) 1) ↦
    maximal (ρ + e n • (1 : Matrix ι ι ℂ)) (σ + e n • (1 : Matrix ι ι ℂ)) b -
    petz (shift_pos hρ (he n)).isHermitian (shift_pos hσ (he n)).isHermitian b
  have hg (n : ℕ) := integral_gap (shift_pos hρ (he n)).posSemidef (shift_pos hσ (he n)) hf
  have hint : ∀ n, Integrable (G n) μ := fun n ↦ (hg n).1
  have hsub : Tendsto (fun n ↦ ∫ b, G n b ∂μ) atTop (𝓝 (m - s)) :=
    (hu.sub hl).congr (fun n ↦ (hg n).2.symm)
  have hnn : ∀ n b, 0 ≤ G n b := fun n b ↦ sub_nonneg.mpr
    (strict_resolvent (shift_pos hρ (he n)).posSemidef (shift_pos hσ (he n)) b.2.1 b.2.2
      (fun heq ↦ hn ((regularized_commute_iff ρ σ (e n)).mp heq))).le
  suffices h : s < m from ⟨h.le, iff_of_false h.ne hc⟩
  refine strict_of_limits hm hint hnn (fun b ↦ ?_) hsub
  have hi := KernelEquality.joint_invertible hρ hσ hs b.2.1 b.2.2
  obtain ⟨r, hr, hr'⟩ := exists_between (strict_joint hρ hσ b.2.1 b.2.2 hi hn)
  refine ⟨r - petz hρ.isHermitian hσ.isHermitian b, sub_pos.mpr hr, ?_⟩
  exact ((maximal_tendsto hi he0).eventually (lt_mem_nhds hr')).mono fun n ht ↦
    sub_le_sub (le_of_lt ht) (petz_regularize_le hρ hσ b.2.1 b.2.2 (he n)
      (shift_pos hρ (he n)) (shift_pos hσ (he n)))

/-- The extension of the equality criterion to arbitrary supports for finite values. -/
theorem arbitrary_finite (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hf : represented f μ a c d) (he : ∀ n : ℕ, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hlim : let U := supportFrame (hρ.add hσ)
            finiteLimits (compress_psd U hρ) (compress_psd U hσ) f he s m) :
    s ≤ m ∧ (s = m ↔ ρ * σ = σ * ρ ∨ quadraticOnHalfLine f) := by
  let U := supportFrame (hρ.add hσ)
  have h := finite_joint (compress_psd U hρ) (compress_psd U hσ)
    (joint_compress_posDef hρ hσ) hf he he0 hlim
  exact ⟨h.1, h.2.trans (or_congr (joint_compress_iff hρ hσ) Iff.rfl)⟩

end HMResidual
