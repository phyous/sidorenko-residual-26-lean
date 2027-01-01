/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Sidorenko.Order

namespace Sidorenko
open List

def bill (D m : Nat) (e : Pair) (ls : List Pair) : Int :=
  if terminal D m e then 2 * (same e ls : Int)
  else if D = 26 then 1 else (same e ls : Int)

def bank (D m : Nat) (ls : List Pair) : List Pair → Int
  | [] => 0
  | e::es => bill D m e ls + bank D m (e::ls) es

def bonus (D m : Nat) : Int := max 0 ((D : Int) - m - 26)

theorem same_nil_of_notMem (e : Pair) (ls : List Pair) (h : e ∉ ls) :
    same e ls = 0 := by
  unfold same
  induction ls with
  | nil => simp
  | cons f fs ih =>
    simp only [mem_cons, not_or] at h
    simp [own, h.1]
    exact ih h.2

variable {V : Type*} [AddCommGroup V]

theorem bank_pairs (basis : Pair → Option (V × V))
    (D m : Nat) (es ls : List Pair) (hd : es.Nodup)
    (hx : ∀ e ∈ es, e ∉ ls) :
    bank D m ls ((reversePairEntries basis es).map Prod.fst) ≤
    (if D = 26 then 2 else 1 : Int) * es.countP (fun e => (basis e).isSome) +
    (if D ≠ 26 ∧ D ≤ m + 20 then (es.countP late : Int) else 0) := by
  induction es generalizing ls with
  | nil => simp [reversePairEntries, bank]
  | cons e es ih =>
    obtain ⟨hne,hd⟩ := nodup_cons.mp hd
    have hz := same_nil_of_notMem e ls (hx e (mem_cons_self ..))
    have hz1 : same e (e :: ls) = 1 := by
      unfold same at hz ⊢
      simp [hz, own]
    have h0 : ∀ f ∈ es, f ∉ ls := fun f hf => hx f (mem_cons_of_mem e hf)
    have h1 : ∀ f ∈ es, f ∉ e :: e :: ls := by
      intro f hf
      have hne' : f ≠ e := by rintro rfl; exact hne hf
      simp [hne',h0 f hf]
    have hrec : reversePairEntries basis (e::es) =
        (pairSlots basis e).reverse ++ reversePairEntries basis es := by rfl
    rw [hrec, map_append, countP_cons, countP_cons]
    cases hb : basis e with
    | none =>
      have hi := ih ls hd h0
      simp only [pairSlots, hb, reverse_nil, map_nil, nil_append, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split_ifs at hi ⊢ <;> simp_all only [Nat.cast_add] <;> omega
    | some pair =>
      have hi := ih (e::e::ls) hd h1
      rcases pair with ⟨x,y⟩
      simp only [pairSlots, hb, reverse_cons, reverse_nil, nil_append, cons_append, map_cons,
        map_nil, cons_append, bank, Option.isSome_some, ↓reduceIte, bill, hz, hz1, terminal,
        Bool.and_eq_true, decide_eq_true_eq]
      by_cases he : D = 26 <;> by_cases hl : D ≤ m + 20 <;> cases h : late e <;>
        simp [he,hl,h] at hi ⊢ <;> omega

theorem bank_placed (basis : Pair → Option (V × V))
    (D m : Nat) (hm : placedActiveCount basis = m) (hD : 26 ≤ D) :
    bank D m [] ((placed basis).map Prod.fst) ≤ 2 * (m : Int) - D + 26 + bonus D m := by
  have hb := bank_pairs basis D m allowed.reverse [] (nodup_reverse.mpr allowed_nodup) (by simp)
  rw [reversePairEntries_reverse_eq_placed, countP_reverse, countP_reverse, lateCount] at hb
  unfold placedActiveCount at hm
  rw [hm] at hb
  unfold bonus
  split_ifs at hb <;> omega

end Sidorenko
