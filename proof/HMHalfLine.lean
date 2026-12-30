import HMRepresented
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace HMResidual
open MeasureTheory Filter Topology
open scoped ENNReal

local notation "T" => Set.Ici (0 : ℝ)
local notation "I" => Set.Ioo (0 : ℝ) 1
local notation "U" => (Set.ofPred (fun t : T ↦ 0 < (t : ℝ)))

/-!
Change from the positive-argument half-line formula of Hiai and Mosonyi
(2.2) to the bounded-parameter representation used in HMRepresented.
The measure need not be finite or atomless. In particular we deduce the
absence of an atom at zero by taking the endpoint limit in ℝ≥0∞.
-/

variable {η : Measure T} {f : ℝ → ℝ} {b d : ℝ}

private theorem resolvent_integrable
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : T ↦ (x + (t : ℝ))⁻¹) η := by
  refine (hint.const_mul (1 + x⁻¹)).mono' (by fun_prop) (.of_forall fun t ↦ ?_)
  have ht : (0 : ℝ) ≤ t.val := t.property
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp
  nlinarith [mul_nonneg hx.le ht]

private def ray (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem ray_pos (n : ℕ) : 0 < ray n := by unfold ray; positivity

private theorem ray_lim : Tendsto ray atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem residual_tendsto
    (hcont : ContinuousWithinAt f T 0)
    (hrep : ∀ x : ℝ, 0 < x →
      f x = f 1 + b * (x - 1) + d * (x - 1)^2 +
        ∫ t : T, (x - 1)^2 / (x + (t : ℝ)) ∂η) :
    Tendsto (fun n ↦ ∫ t : T, (ray n + (t : ℝ))⁻¹ ∂η)
      atTop (𝓝 (f 0 - (f 1 + b * (0 - 1) + d * (0 - 1)^2))) := by
  have hf : Tendsto (fun n ↦ f (ray n)) atTop (𝓝 (f 0)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ray_lim, .of_forall (fun n ↦ (ray_pos n).le)⟩)
  have hp := ray_lim.sub_const (1 : ℝ)
  have hq := (hf.sub (((tendsto_const_nhds (x := f 1)).add (hp.const_mul b)).add
    ((hp.pow 2).const_mul d))).div (hp.pow 2) (by norm_num)
  rw [show (0 - 1 : ℝ)^2 = 1 by norm_num, div_one] at hq
  rw [show (0 - 1 : ℝ)^2 = 1 by norm_num]
  refine hq.congr' ?_
  filter_upwards [ray_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change (f (ray n) - _) / (ray n - 1)^2 = _
  rw [hrep _ (ray_pos n), add_sub_cancel_left, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hn.ne))]
  simp only [div_eq_mul_inv, integral_const_mul, mul_comm]

private theorem inverse_moment_limit
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η) :
    Tendsto (fun n ↦ ENNReal.ofReal (∫ t : T, (ray n + (t : ℝ))⁻¹ ∂η))
      atTop (𝓝 (∫⁻ t : T, (ENNReal.ofReal (t : ℝ))⁻¹ ∂η)) := by
  let G (n : ℕ) (t : T) := (ENNReal.ofReal (ray n + (t : ℝ)))⁻¹
  have lim : Tendsto (fun n ↦ ∫⁻ t, G n t ∂η)
      atTop (𝓝 (∫⁻ t : T, (ENNReal.ofReal (t : ℝ))⁻¹ ∂η)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (f := G) (F := fun t : T ↦ (ENNReal.ofReal (t : ℝ))⁻¹)
      (fun n ↦ by unfold G; fun_prop) (.of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · intro i j hij
      apply ENNReal.inv_le_inv.mpr
      apply ENNReal.ofReal_le_ofReal
      exact add_le_add_left (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hij) 1)) _
    · have h := ENNReal.tendsto_ofReal (ray_lim.add_const (t : ℝ))
      rw [zero_add] at h
      exact tendsto_inv_iff.mpr h
  refine lim.congr (fun n ↦ ?_)
  have hp (t : T) : 0 < ray n + (t : ℝ) := add_pos_of_pos_of_nonneg (ray_pos n) t.2
  rw [ofReal_integral_eq_lintegral_ofReal (resolvent_integrable hint (ray_pos n))
    (.of_forall fun t ↦ (inv_pos.mpr (hp t)).le)]
  simp only [G, ENNReal.ofReal_inv_of_pos (hp _)]

/-- The endpoint is forced by right continuity, even if the input measure
on the closed half-line is allowed to charge zero. -/
theorem hm22_endpoint
    (hcont : ContinuousWithinAt f T 0)
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η)
    (hrep : ∀ x : ℝ, 0 < x →
      f x = f 1 + b * (x - 1) + d * (x - 1)^2 +
        ∫ t : T, (x - 1)^2 / (x + (t : ℝ)) ∂η) :
    (∀ᵐ t : T ∂η, 0 < (t : ℝ)) ∧
    Integrable (fun t : T ↦ (t : ℝ)⁻¹) η ∧
    f 0 = f 1 - b + d + ∫ t : T, (t : ℝ)⁻¹ ∂η := by
  let L := f 0 - (f 1 + b * (0 - 1) + d * (0 - 1)^2)
  let F (t : T) := (ENNReal.ofReal (t : ℝ))⁻¹
  have hlim := residual_tendsto hcont hrep
  have hL : 0 ≤ L := ge_of_tendsto hlim (.of_forall fun n ↦
    integral_nonneg (fun t ↦ (inv_pos.mpr
      (add_pos_of_pos_of_nonneg (ray_pos n) t.2)).le))
  have hlint : ∫⁻ t, F t ∂η = ENNReal.ofReal L :=
    tendsto_nhds_unique (inverse_moment_limit hint) (ENNReal.tendsto_ofReal hlim)
  have hfin : ∫⁻ t, F t ∂η ≠ ∞ := by rw [hlint]; exact ENNReal.ofReal_ne_top
  have hmeas : Measurable F := by unfold F; fun_prop
  have hae := ae_lt_top hmeas hfin
  have heq : (fun t ↦ (F t).toReal) = (fun t : T ↦ (t : ℝ)⁻¹) := by
    funext t
    exact (ENNReal.toReal_inv _).trans (congrArg Inv.inv (ENNReal.toReal_ofReal t.2))
  refine ⟨hae.mono (fun _ h ↦ ENNReal.ofReal_pos.mp (ENNReal.inv_lt_top.mp h)), ?_, ?_⟩
  · rw [← heq]
    exact integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin
  · have hi := integral_toReal hmeas.aemeasurable hae
    rw [heq, hlint, ENNReal.toReal_ofReal hL] at hi
    rw [hi]
    unfold L
    ring

/-- The map is defined on the positive part of the closed ray. -/
def halfLineParam (t : U) : I :=
  ⟨(t.1 : ℝ) / (1 + (t.1 : ℝ)), by
    have ht : 0 < (t.1 : ℝ) := t.2
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩⟩

private def halfLineDensity (t : U) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + (t.1 : ℝ))⁻¹

/-- Weight by (1 + t)⁻¹ before pushing forward along t ↦ t/(1+t). -/
def halfLineMeasure (η : Measure T) : Measure I :=
  ((η.comap (Subtype.val : U → T)).withDensity halfLineDensity).map halfLineParam

private theorem halfLineParam_meas : Measurable halfLineParam := by
  unfold halfLineParam
  exact Measurable.subtype_mk (by fun_prop)

private theorem halfLineDensity_meas : Measurable halfLineDensity := by
  unfold halfLineDensity
  fun_prop

private theorem halfLine_kernel (x : ℝ) (hx : 0 ≤ x) (t : U) :
    (halfLineDensity t).toReal • scalarTerm x (halfLineParam t) =
      (x - 1)^2 / (x + (t.1 : ℝ)) := by
  have ht : 0 < (t.1 : ℝ) := t.2
  simp only [halfLineDensity, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + (t.1 : ℝ))⁻¹),
    smul_eq_mul, scalarTerm, halfLineParam]
  have hid : (1 - (t.1 : ℝ) / (1 + (t.1 : ℝ))) * x + (t.1 : ℝ) / (1 + (t.1 : ℝ)) =
      (x + (t.1 : ℝ)) / (1 + (t.1 : ℝ)) := by field_simp; ring
  rw [hid]
  field_simp

private theorem halfLine_transfer
    (hae : ∀ᵐ t : T ∂η, 0 < (t : ℝ))
    {g : I → ℝ} {k : T → ℝ} (hg : Measurable g)
    (hid : ∀ t : U, (halfLineDensity t).toReal • g (halfLineParam t) = k t.1)
    (hk : Integrable k η) :
    Integrable g (halfLineMeasure η) ∧ (∫ y, g y ∂halfLineMeasure η) = ∫ t, k t ∂η := by
  let ν := η.comap (Subtype.val : U → T)
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_subtypeVal
  have hm : ν.map (Subtype.val : U → T) = η :=
    (map_comap_subtypeVal hU η).trans (Measure.restrict_eq_self_of_ae_mem hae)
  have hv : Integrable k (ν.map (Subtype.val : U → T)) := by rwa [hm]
  have hfin : ∀ᵐ t ∂ν, halfLineDensity t < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  unfold halfLineMeasure
  constructor
  · rw [integrable_map_measure hg.aestronglyMeasurable halfLineParam_meas.aemeasurable,
      integrable_withDensity_iff_integrable_smul' halfLineDensity_meas hfin]
    simp only [Function.comp_apply, hid]
    exact (integrable_map_measure hv.aestronglyMeasurable
      measurable_subtypeVal.aemeasurable).mp hv
  · rw [integral_map halfLineParam_meas.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul halfLineDensity_meas hfin]
    simp only [hid]
    rw [← integral_map measurable_subtypeVal.aemeasurable hv.aestronglyMeasurable, hm]

/-- The extra weight makes the image measure finite. -/
theorem halfLineMeasure_finite
    (hae : ∀ᵐ t : T ∂η, 0 < (t : ℝ))
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η) :
    IsFiniteMeasure (halfLineMeasure η) := by
  have h1 := (halfLine_transfer (g := fun _ ↦ (1 : ℝ)) hae measurable_const
    (fun t ↦ by
      have ht : 0 < (t.1 : ℝ) := t.2
      simp only [halfLineDensity, smul_eq_mul, mul_one]
      exact ENNReal.toReal_ofReal (by positivity)) hint).1
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1

/-- Convert the positive-argument half-line formula to the representation
on all x ≥ 0. No inverse moment or separate endpoint formula is assumed. -/
theorem represented_of_hm22
    (hcont : ContinuousWithinAt f T 0)
    (hint : Integrable (fun t : T ↦ (1 + (t : ℝ))⁻¹) η)
    (hrep : ∀ x : ℝ, 0 < x →
      f x = f 1 + b * (x - 1) + d * (x - 1)^2 +
        ∫ t : T, (x - 1)^2 / (x + (t : ℝ)) ∂η) :
    represented f (halfLineMeasure η) (f 1 - b) b d := by
  obtain ⟨hae, hi, hz⟩ := hm22_endpoint hcont hint hrep
  intro x hx
  have hk : Integrable (fun t : T ↦ (x - 1)^2 / (x + (t : ℝ))) η := by
    have hu : Integrable (fun t : T ↦ (x + (t : ℝ))⁻¹) η := by
      rcases hx.eq_or_lt with rfl | hx
      · simpa only [zero_add] using hi
      · exact resolvent_integrable hint hx
    simpa only [div_eq_mul_inv] using hu.const_mul ((x - 1)^2)
  have hh := halfLine_transfer (g := fun y : I ↦ scalarTerm x y) hae
    (by unfold scalarTerm; fun_prop) (halfLine_kernel x hx) hk
  refine ⟨hh.1, ?_⟩
  rw [hh.2]
  rcases hx.eq_or_lt with rfl | hx
  · simpa only [show (0 - 1 : ℝ)^2 = 1 by norm_num, zero_add, mul_zero, add_zero,
      mul_one, one_div] using hz
  · rw [hrep x hx]
    ring

end HMResidual
