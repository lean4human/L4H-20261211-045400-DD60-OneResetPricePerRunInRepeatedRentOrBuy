import RentStep

noncomputable section
namespace PriceRun
open Classical
variable {K : ℝ} (F : Family K)

def choice (x a : ℝ) := act F a (x+a)
def nextCarry (x a : ℝ) := keep (choice F x a) (x+a)

def answer : ℝ → Bool → List ℝ → Bool
  | _, prev, [] => prev
  | x, _, a::xs => answer (nextCarry F x a) (choice F x a) xs

def trace (x : ℝ) (xs : List ℝ) :=
  List.ofFn fun i : Fin xs.length => answer F x false (xs.take (i.val+1))

theorem trace_cons (x a : ℝ) (xs : List ℝ) :
    trace F x (a::xs) = choice F x a :: trace F (nextCarry F x a) xs := by
  unfold trace
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  cases xs with
  | nil => exact Fin.elim0 i
  | cons b ys => rfl

def cost (K x : ℝ) (xs : List ℝ) (rs : List Bool) :=
  (xs.zip rs).foldr
    (fun (p : ℝ × Bool) (f : ℝ → ℝ) (z : ℝ) =>
       z+p.1 + fee K p.2 + f (keep p.2 (z+p.1)))
    (fun _ => 0) x

theorem cost_cons (K x a : ℝ) (b : Bool) (xs : List ℝ) (bs : List Bool) :
    cost K x (a::xs) (b::bs) = x+a+fee K b + cost K (keep b (x+a)) xs bs := rfl

def inc (a b : ℝ) := @ite ℕ (a=b) (Classical.propDecidable _) 0 1
def count : ℝ → List ℝ → ℕ
  | _, [] => 1
  | a, b::xs => inc a b + count b xs

theorem count_eq (a : ℝ) (xs : List ℝ) (n : ℕ) :
    (((a::xs).zip xs).foldl (fun k p => k + inc p.1 p.2) n) + 1 =
      n + count a xs := by
  induction xs generalizing a n with
  | nil => rfl
  | cons b xs ih =>
    rw [count,← Nat.add_assoc,← ih b (n+inc a b)]
    rfl

theorem charge (a b : ℝ) :
    (inc a b : ℝ)*K = (if a=b then 0 else K) := by
  by_cases h : a=b <;> simp [inc,h]

theorem session (a : ℝ) (xs : List ℝ) (bs : List Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hs : ∀ z ∈ xs, 0 ≤ z)
    (hl : bs.length = (a::xs).length) :
    cost K x (a::xs) (trace F x (a::xs)) ≤
      cost K y (a::xs) bs + (W F a x - W F a y) + count a xs * K := by
  induction xs generalizing a bs x y with
  | nil =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      rw [trace_cons,cost_cons,cost_cons,count,Nat.cast_one,one_mul]
      have z (t : ℝ) (rs : List Bool) : cost K t [] rs = 0 := rfl
      rw [z,z,add_zero,add_zero]
      exact last F ha hx hy b
  | cons c xs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hc := hs c (by simp)
      have xp := add_nonneg hx ha
      have yp := add_nonneg hy ha
      have nx : 0 ≤ nextCarry F x a := keep_pos _ xp
      have ny := keep_pos b yp
      have recu := ih c bs _ _ nx ny hc (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (Nat.succ.inj hl)
      have ch := turn F hc ha nx ny
      have on := online F ha xp
      have off := offline F ha yp b
      rw [trace_cons,cost_cons,cost_cons,count,Nat.cast_add,add_mul,charge]
      unfold nextCarry choice at recu ch
      unfold nextCarry choice
      have id (u : ℝ) : W F a u = u + pot F a (u+a) - pot F a a := rfl
      rw [id x,id y]
      linarith only [recu,ch,on,off]
end PriceRun
