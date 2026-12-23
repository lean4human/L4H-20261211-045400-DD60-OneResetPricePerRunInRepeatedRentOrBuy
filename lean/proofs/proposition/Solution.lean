import Target
import RentSession

open PriceRun

theorem wishpool_solution : wishpool_target_prop := by
  intro K hk
  let F : Family K := fun _ ha => Classical.choice (existsBias hk ha)
  refine ⟨answer F 0 false, ?_⟩
  intro xs hs
  cases xs with
  | nil =>
    intro P h
    change 3 ≤ 0 at h
    omega
  | cons a xs =>
    intro P _ first bs hl
    have eq : P = count a xs := by
      have e := count_eq a xs 1
      change P + 1 = 1 + count a xs at e
      omega
    change 0 + fee K false + cost K 0 (a::xs) (trace F 0 (a::xs)) ≤
      0 + fee K first + cost K 0 (a::xs) bs + P * K
    have h := session F a xs bs 0 0 le_rfl le_rfl (hs a (by simp))
      (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hl
    rw [eq]
    have v : 0 ≤ fee K first := by cases first <;> simp [fee,hk.le]
    have z : fee K false = 0 := rfl
    linarith
