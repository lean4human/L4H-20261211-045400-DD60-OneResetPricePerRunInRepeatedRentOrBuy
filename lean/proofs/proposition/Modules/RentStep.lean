import RentPotential
noncomputable section
namespace PriceRun
open Classical

variable {K : ℝ}
abbrev Family (K : ℝ) := ∀ a : ℝ, 0 ≤ a → Bias K a
variable (F : Family K)
def pot (a x : ℝ) := if h : 0 ≤ a then (F a h).H x else 0
def W (a x : ℝ) := x + pot F a (x+a) - pot F a a
def act (a x : ℝ) : Bool := decide (K ≤ W F a x)
def fee (K : ℝ) (b : Bool) := if b then K else 0
def keep (b : Bool) (x : ℝ) := if b then 0 else x

theorem zeroW (a : ℝ) : W F a 0 = 0 := by simp [W]
theorem bounds {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ pot F a x ∧ pot F a x ≤ K := by
  rw [pot,dite_eq_left ha]
  exact ⟨(F a ha).zero.ge.trans ((F a ha).mono (show 0 ≤ (0:ℝ) from le_rfl) hx hx),(F a ha).upper x hx⟩

theorem equation {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    pot F a x = min K (W F a x) := by
  simp only [W,pot,dite_eq_left ha]
  exact (F a ha).step x hx

theorem online {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    fee K (act F a x) + W F a (keep (act F a x) x) = pot F a x := by
  rw [equation F ha hx]
  by_cases h : K ≤ W F a x
  · simp [fee,keep,act,h,zeroW]
  · simp [fee,keep,act,h,min_eq_right (le_of_not_ge h)]

theorem offline {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (b : Bool) :
    pot F a x ≤ fee K b + W F a (keep b x) := by
  rw [equation F ha hx]
  cases b <;> simp [fee,keep,zeroW]

theorem turn {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    W F a x - W F a y ≤ W F b x - W F b y + (if b = a then 0 else K) := by
  by_cases e : b = a
  · simp [e]
  rw [ite_eq_right e]
  unfold W
  have mono {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (h : u ≤ v) :
      pot F c (u+c) ≤ pot F c (v+c) := by
    simp only [pot,dite_eq_left hc]
    exact (F c hc).mono (add_nonneg hu hc) (add_nonneg (hu.trans h) hc)
      (add_le_add_left h c)
  rcases le_total x y with h|h
  · linarith [mono ha hx h,(bounds F hb (add_nonneg hx hb)).1,
      (bounds F hb (add_nonneg hy hb)).2]
  · linarith [mono hb hy h,(bounds F ha (add_nonneg hy ha)).1,
      (bounds F ha (add_nonneg hx ha)).2]

theorem keep_pos (b : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ keep b x := by
  cases b <;> simp [keep,hx]

theorem last {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (b : Bool) :
    x+a + fee K (act F a (x+a)) ≤
      y+a + fee K b + (W F a x - W F a y) + K := by
  have fa : fee K (act F a (x+a)) ≤ pot F a (x+a) := by
    rw [equation F ha (add_nonneg hx ha)]
    by_cases h : K ≤ W F a (x+a)
    · simp [act,fee,h]
    · have hh := (bounds F ha (add_nonneg hx ha)).1
      rw [equation F ha (add_nonneg hx ha)] at hh
      simpa only [act,fee,h,decide_false,Bool.false_eq_true,ite_false] using hh
  have fb := bounds F ha (add_nonneg hy ha)
  have fk : 0 ≤ fee K b := by cases b <;> simp [fee]; linarith [fb.1,fb.2]
  unfold W
  linarith [fb.2]
end PriceRun
