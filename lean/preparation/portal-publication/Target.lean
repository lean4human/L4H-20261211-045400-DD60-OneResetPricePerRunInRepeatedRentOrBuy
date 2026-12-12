import Mathlib

def wishpool_target_prop : Prop :=
  let bill := fun (K history : ℝ) (reset : Bool) =>
    history + (if reset then K else 0)
  let sessionCost := fun (K : ℝ) (increments : List ℝ)
      (first : Bool) (later : List Bool) =>
    bill K 0 first +
      (increments.zip later).foldr
        (fun (step : ℝ × Bool) (remaining : ℝ → ℝ) (carry : ℝ) =>
          let history := carry + step.1
          bill K history step.2 + remaining (if step.2 then 0 else history))
        (fun _ : ℝ => 0) 0
  let actions := fun (rule : List ℝ → Bool) (increments : List ℝ) =>
    List.ofFn fun i : Fin increments.length => rule (increments.take (i.val + 1))
  let runCount : List ℝ → ℕ := fun increments =>
    match increments with
    | [] => 0
    | _ :: rest =>
      (increments.zip rest).foldl
        (fun (runs : ℕ) (rates : ℝ × ℝ) =>
          runs + @ite ℕ (rates.1 = rates.2) (Classical.propDecidable _) 0 1) 1
  ∀ K : ℝ, 0 < K →
    ∃ rule : List ℝ → Bool,
      ∀ (increments : List ℝ), (∀ a ∈ increments, 0 ≤ a) →
        let P := runCount increments
        3 ≤ P →
          ∀ (first : Bool) (later : List Bool), later.length = increments.length →
            sessionCost K increments (rule []) (actions rule increments) ≤
              sessionCost K increments first later + (P : ℝ) * K
