import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
The scalar decomposition of the gap between maximal and standard
resolvent kernels, in the two spectral bases. The first state
may have zero eigenvalues.
-/
noncomputable section
namespace HMResidual

open Matrix

/-- Two complex values, weighted by the two eigenvalues and the kernel parameter. -/
theorem entry_gap {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (l k : ℂ) :
    a * p * Complex.normSq l + b * q * Complex.normSq k -
      Complex.normSq (↑(a * p) * l + ↑(b * q) * k) / (a * p + b * q) =
      a * b * p * q * Complex.normSq (l - k) / (a * p + b * q) := by
  have hn : 0 < a * p + b * q :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha.le hp) (mul_pos hb hq)
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hn.ne']
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im]
  ring

variable {ι : Type*} [Fintype ι] {a b : ℝ} {p q : ι → ℝ}
  {l k d : Matrix ι ι ℂ}

/-- Sum of the two squared terms prior to minimizing entry by entry. -/
def energy (a b : ℝ) (p q : ι → ℝ) (l k : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, (a * p i * Complex.normSq (l i j) + b * q j * Complex.normSq (k i j))

/-- The Petz quadratic contrast in the mixed spectral coordinates. -/
def contrast (a b : ℝ) (p q : ι → ℝ) (d : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (d i j) / (a * p i + b * q j)

/-- Each summand is nonnegative, including when p i = 0. -/
theorem sum_gap (ha : 0 < a) (hb : 0 < b) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j)
    (hd : ∀ i j, d i j = ↑(a * p i) * l i j + ↑(b * q j) * k i j) :
    energy a b p q l k - contrast a b p q d =
      ∑ i, ∑ j, a * b * p i * q j * Complex.normSq (l i j - k i j) /
        (a * p i + b * q j) := by
  unfold energy contrast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hd i j]
  exact entry_gap ha hb (hp i) (hq j) _ _

/-- Equality forces agreement exactly on the active eigenvalue pairs. -/
theorem eq_iff_support (ha : 0 < a) (hb : 0 < b) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 < q j)
    (hd : ∀ i j, d i j = ↑(a * p i) * l i j + ↑(b * q j) * k i j) :
    energy a b p q l k = contrast a b p q d ↔
      ∀ i j, p i = 0 ∨ l i j = k i j := by
  let R (i j : ι) := a * b * p i * q j * Complex.normSq (l i j - k i j) /
    (a * p i + b * q j)
  have hn (i j : ι) : 0 < a * p i + b * q j :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hp i)) (mul_pos hb (hq j))
  have hr (i j : ι) : 0 ≤ R i j :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos ha hb).le (hp i)) (hq j).le)
        (Complex.normSq_nonneg _)) (hn i j).le
  rw [← sub_eq_zero, sum_gap ha hb hp hq hd]
  change (∑ i, ∑ j, R i j) = 0 ↔ _
  constructor
  · intro h i j
    have hc : (∑ t, R i t) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ ↦ Finset.sum_nonneg (fun t _ ↦ hr s t))).mp h i (Finset.mem_univ _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hr i t)).mp hc j
      (Finset.mem_univ _)
    by_cases hz : p i = 0
    · exact Or.inl hz
    · right
      have hp' : 0 < a * b * p i * q j :=
        mul_pos (mul_pos (mul_pos ha hb) (lt_of_le_of_ne (hp i) (Ne.symm hz))) (hq j)
      unfold R at h0
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
        ((mul_eq_zero.mp (h0.resolve_right (hn i j).ne')).resolve_left hp'.ne'))
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases h i j with hi | hij
    · simp [R, hi]
    · simp [R, hij]

variable [DecidableEq ι]

/-- Equality after summation forces the weighted mixed-basis matrix to vanish. -/
theorem weighted_zero (ha : 0 < a) (hb : 0 < b) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 < q j)
    (hd : ∀ i j, d i j = ↑(a * p i) * l i j + ↑(b * q j) * k i j)
    (he : energy a b p q l k = contrast a b p q d) :
    diagonal (fun i ↦ (p i : ℂ)) * (l - k) * diagonal (fun j ↦ (q j : ℂ)) = 0 := by
  ext i j : 1
  rw [mul_diagonal, diagonal_mul, Matrix.sub_apply, Matrix.zero_apply]
  rcases (eq_iff_support ha hb hp hq hd).mp he i j with hi | hij
  · simp [hi]
  · simp [hij]

end HMResidual
