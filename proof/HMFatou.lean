import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Keeping a strict gap under regularization

In the arbitrary-support argument each regularized difference is a finite
integral of nonnegative kernel gaps. A strict pointwise limit suffices
even without an integrable majorant or a uniform lower bound.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HMResidual

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {g : ℕ → α → ℝ} {m s : ℝ}

/-- Fatou's lower bound, using the positive part in the extended half-line. -/
theorem gap_fatou (hint : ∀ n, Integrable (g n) μ) (hnn : ∀ n x, 0 ≤ g n x)
    (hlim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (m - s))) :
    (∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop ∂μ) ≤
      ENNReal.ofReal (m - s) := by
  have hmeas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (g n x)) μ :=
    fun n ↦ (hint n).aemeasurable.ennreal_ofReal
  have heq : (fun n ↦ ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) =
      (fun n ↦ ENNReal.ofReal (∫ x, g n x ∂μ)) := by
    funext n
    exact (ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall (hnn n))).symm
  refine (lintegral_liminf_le' (u := atTop) hmeas).trans_eq ?_
  rw [heq]
  exact (ENNReal.tendsto_ofReal hlim).liminf_eq

/-- A positive eventual lower bound may depend on the kernel parameter. -/
theorem strict_of_limits (hm : μ ≠ 0)
    (hint : ∀ n, Integrable (g n) μ) (hnn : ∀ n x, 0 ≤ g n x)
    (hpos : ∀ x, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d ≤ g n x)
    (hlim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (m - s))) :
    s < m := by
  by_contra! hle
  have hb := gap_fatou hint hnn hlim
  rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)] at hb
  have hmeas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (g n x)) μ :=
    fun n ↦ (hint n).aemeasurable.ennreal_ofReal
  have hzero := (lintegral_eq_zero_iff' (AEMeasurable.liminf hmeas)).mp
    (le_antisymm hb bot_le)
  have : (ae μ).NeBot := ae_neBot.mpr hm
  obtain ⟨x, hx⟩ := hzero.exists
  obtain ⟨d, hd, he⟩ := hpos x
  have hle' : ENNReal.ofReal d ≤ liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop :=
    le_liminf_of_le (h := he.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn)
  exact (not_le_of_gt hd) (ENNReal.ofReal_eq_zero.mp
    (le_antisymm (hle'.trans_eq hx) bot_le))

/-- It suffices to have a strictly positive pointwise limit. -/
theorem strict_of_pointwise_limits {G : α → ℝ} (hm : μ ≠ 0)
    (hint : ∀ n, Integrable (g n) μ) (hnn : ∀ n x, 0 ≤ g n x)
    (hpos : ∀ x, 0 < G x)
    (hpt : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)))
    (hlim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (m - s))) :
    s < m := by
  refine strict_of_limits hm hint hnn (fun x ↦ ?_) hlim
  obtain ⟨d, hd, hdx⟩ := exists_between (hpos x)
  exact ⟨d, hd, ((hpt x).eventually (lt_mem_nhds hdx)).mono fun _ hn ↦ le_of_lt hn⟩

/-- In the commuting case the gap vanishes at every regularization. -/
theorem equal_of_limits (hz : ∀ n x, g n x = 0)
    (hlim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (m - s))) :
    s = m := by
  have ht : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simp only [hz, integral_zero]
    exact tendsto_const_nhds
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim ht)).symm

end HMResidual
