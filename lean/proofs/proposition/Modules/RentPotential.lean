import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- V. Schiavo, arXiv:2611.06955v1, §5.B, first question.
The bounded potential is evaluated before deciding whether to reset. -/
noncomputable section
namespace PriceRun
open Finset

structure Bias (K a : ℝ) where
  H : ℝ → ℝ
  mono : MonotoneOn H (Set.Ici 0)
  zero : H 0 = 0
  upper : ∀ x, 0 ≤ x → H x ≤ K
  step : ∀ x, 0 ≤ x → H x = min K (x + H (x+a) - H a)

def tail (a d x : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, max (d - x - i*a) 0

theorem shift (a d x : ℝ) (n : ℕ) :
    tail a d x n + max (d-x-n*a) 0 = tail a d (x+a) n + max (d-x) 0 := by
  unfold tail
  rw [← sum_range_succ, sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  ring

theorem existsBias {K a : ℝ} (hk : 0 < K) (ha : 0 ≤ a) : Nonempty (Bias K a) := by
  classical
  rcases ha.eq_or_lt with e|pa
  · subst a
    refine ⟨⟨fun x => if x = 0 then 0 else K, ?_, by simp, ?_, ?_⟩⟩
    · intro x hx y hy h
      change 0 ≤ x at hx
      by_cases t : y = 0
      · subst y; rw [le_antisymm h hx]
      · simp only [ite_eq_right t]; split <;> linarith
    · intro x hx; split <;> linarith
    · intro x hx
      by_cases e : x = 0
      · simp [e,hk.le]
      · simp [e,hx]
  obtain ⟨m,hm⟩ := exists_nat_gt (K/a)
  let n := m+1
  have big : K ≤ (n:ℝ)*a := by
    have u := (div_lt_iff₀ pa).mp hm
    simp only [n,Nat.cast_add,Nat.cast_one]
    nlinarith
  have cont : Continuous (fun d => tail a d 0 n) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_id.sub continuous_const).sub continuous_const).max continuous_const
  have lo : tail a 0 0 n ≤ K := by
    apply le_trans _ hk.le
    apply sum_nonpos
    intro i _
    exact max_le (by simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) ha) le_rfl
  have hi : K ≤ tail a K 0 n := by
    have v := shift a K 0 n
    have u : 0 ≤ tail a K (0+a) n := sum_nonneg fun _ _ => le_max_right _ _
    rw [sub_zero, max_eq_right (sub_nonpos.mpr big),max_eq_left hk.le] at v
    linarith
  obtain ⟨d,⟨hd,dk⟩,ed⟩ := intermediate_value_Icc hk.le cont.continuousOn
    (show K ∈ Set.Icc _ _ from ⟨lo,hi⟩)
  change tail a d 0 n = K at ed
  let H := fun x => K - tail a d x n
  have delta (x : ℝ) (hx : 0 ≤ x) : H (x+a) = H x + max (d-x) 0 := by
    have u := shift a d x n
    rw [max_eq_right (show d-x-n*a ≤ 0 by linarith)] at u
    unfold H
    linarith
  have z : H 0 = 0 := sub_eq_zero.mpr ed.symm
  have da := delta 0 le_rfl
  rw [zero_add,z,zero_add,sub_zero,max_eq_left hd] at da
  refine ⟨⟨H,?_,z,?_,?_⟩⟩
  · intro x hx y hy h
    apply sub_le_sub_left
    apply sum_le_sum
    intro i _
    exact max_le_max (by linarith) le_rfl
  · intro x _
    exact sub_le_self _ (sum_nonneg fun _ _ => le_max_right _ _)
  · intro x hx
    rw [da,delta x hx]
    rcases le_total x d with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right]
      · ring
      · have b : H x ≤ K := sub_le_self _ (sum_nonneg fun _ _ => le_max_right _ _)
        linarith
    · have e : H x = K := by
        apply sub_eq_self.mpr
        apply sum_eq_zero
        intro i _
        exact max_eq_right (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) ha])
      rw [e,min_eq_left (by linarith [le_max_right (d-x) (0:ℝ)])]
end PriceRun
