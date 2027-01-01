/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Sidorenko.Bank

namespace Sidorenko
open List Module

def raw (D m : Nat) (t : Term) : Int :=
  match t.step.kind with
  | .left | .right => (t.v₁ : Int) + t.v₂ - D
  | .both => if terminal D m t.step.edge then 0 else
      (t.w : Int) + t.v₁ + t.v₂ - 2 * D
  | _ => 0

def fee (D m : Nat) (t : Term) : Int :=
  raw D m t +
  match t.step.kind with
  | .global | .quiet => (t.pi : Int)
  | .both => if terminal D m t.step.edge then (t.pi : Int) else 0
  | _ => 0

theorem fee_le (D m : Nat) (t : Term) :
    fee D m t ≤ raw D m t + (t.pi : Int) := by
  cases h : t.step.kind <;> simp [fee,h] <;> split <;> omega

def extra (D m : Nat) (t : Term) : Int :=
  if t.step.kind.nondef then 0 else bonus D m

def charge (s : Step) (e : Pair) : Nat := weight s ⟨e, .global⟩

def out (s : Step) (ls : List Pair) : Nat := (ls.map (fun e => charge s e)).sum

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/- Petersen's termOf_pi_le_reverseWeight argument, evaluating the right endpoint
as a global step regardless of actual type. -/
theorem all_pi_le_charge (e : Pair) (x : V) (xs : List (Entry V))
    (he : e.1 < e.2) (hsorted : ∀ z ∈ xs, z.1.1 < z.1.2) :
    (termOf K e x xs).pi ≤
      ((stepsAfter K [] xs).map (fun s => charge s e)).sum := by
  let t : Step := ⟨e, .global⟩
  have hn : t.kind.nondef = true := rfl
  let p : Pair → Bool := fun f => touches e.1 f || touches e.2 f
  have hrank := termOf_rank_bound (K := K) e x xs
  have hlocal := termOf_localCharge_sum (K := K) e x xs hsorted
  have hglobal : growth K p allPairs xs =
      ((stepsAfter K [] xs).map (fun s => globalUnionCharge s e)).sum := by
    calc
      growth K p allPairs xs = growthAfter K p allPairs [] xs :=
        growth_eq_growthAfter_nil (K := K) p allPairs xs
      _ = ((stepsAfter K [] xs).map (fun s => if p s.edge then s.kind.g else 0)).sum :=
        growthAfter_eq_globalCharge (K := K) p [] xs
      _ = ((stepsAfter K [] xs).map (fun s => globalUnionCharge s e)).sum := by
        simp [globalUnionCharge, p]
  have hcharge := map_sum_le (stepsAfter K [] xs)
      (fun s => localCharge s e)
      (fun s => weight s t + globalUnionCharge s e)
      (by
        intro s hs
        exact localCharge_le_weight_add_global (x := t)
          (stepsAfter_sorted (K := K) [] xs hsorted s hs) he hn)
  have hsplit := map_sum_add (stepsAfter K [] xs)
      (fun s => weight s t) (fun s => globalUnionCharge s e)
  rw [hsplit] at hcharge
  rw [← hlocal, ← hglobal] at hcharge
  have h : (termOf K e x xs).pi + growth K p allPairs xs ≤
      (termOf K e x xs).v₁ + (termOf K e x xs).v₂ := hrank
  simpa [t,charge] using (show (termOf K e x xs).pi ≤
    ((stepsAfter K [] xs).map (fun s => weight s t)).sum from by omega)

theorem two_cap (e : Pair) (ls : List Pair)
    (h : ∀ f ∈ ls, incident e.1 f + incident e.2 f ≤ 2 * own e f) :
    (ls.map (incident e.1)).sum + (ls.map (incident e.2)).sum ≤ 2 * same e ls := by
  have hc := map_sum_le ls (fun f => incident e.1 f + incident e.2 f)
    (fun f => own e f + own e f) (by simpa [two_mul] using h)
  rw [map_sum_add,map_sum_add] at hc
  simpa [same,two_mul] using hc

theorem raw_bound (D m : Nat) (e : Pair) (t : Term) (ls : List Pair)
    (hD : 26 ≤ D) (he : t.step.edge = e)
    (hc : same e ls ≤ 1)
    (hw : t.w + 1 ≤ 2*m)
    (hm : t.v₁ + t.v₂ + (ls.map (incident e.1)).sum + (ls.map (incident e.2)).sum ≤ 22)
    (h1 : late e = false →
       t.w + t.v₁ + t.v₂ + (ls.map (incident e.1)).sum + (ls.map (incident e.2)).sum ≤ 53)
    (h2 : late e = true →
       (ls.map (incident e.1)).sum + (ls.map (incident e.2)).sum ≤ 2 * same e ls) :
    raw D m t + (out t.step ls : Int) + extra D m t ≤ bill D m e ls := by
  have hb : (same e ls : Int) ≤ bill D m e ls := by
    unfold bill
    split_ifs <;> omega
  have hη (a : Point) : (fun f => incident a f) = incident a := rfl
  cases hk : t.step.kind with
  | global => simpa [raw, out, charge, weight, hk, he, extra, Kind.nondef, same] using hb
  | quiet =>
    simp [raw, out, charge, weight, hk, extra, Kind.nondef]
    omega
  | left | right =>
    simp only [raw, out, charge, weight, hk, he, extra, Kind.nondef, Bool.false_eq_true, ↓reduceIte, bonus, hη]
    omega
  | both =>
    simp only [raw, out, charge, weight, hk, he, extra, Kind.nondef, map_sum_add,
      Bool.false_eq_true, ↓reduceIte, bonus]
    by_cases ht : terminal D m e = true
    · rw [bill,ite_eq_left ht,ite_eq_left ht]
      simp only [terminal, Bool.and_eq_true, decide_eq_true_eq] at ht
      specialize h2 ht.2
      omega
    · rw [ite_eq_right ht]
      cases hl : late e with
      | false =>
        have ha := h1 hl
        have ha' : D = 26 → bill D m e ls = 1 := by
          intro h
          rw [bill,ite_eq_right ht,ite_eq_left h]
        by_cases hz : D = 26
        · rw [ha' hz]
          omega
        · omega
      | true =>
        have hgt : m + 20 < D := by simpa [terminal, hl] using ht
        omega


theorem raw_placed (D m : Nat) (basis : Pair → Option (V × V))
    (base later : List (Entry V)) (e : Pair) (x : V)
    (hseq : later ++ (e,x)::base = placed basis)
    (hD : 26 ≤ D) (hm : placedActiveCount basis = m) :
    raw D m (termOf K e x base) +
       (out (termOf K e x base).step (later.map Prod.fst).reverse : Int) +
       extra D m (termOf K e x base) ≤ bill D m e (later.map Prod.fst).reverse := by
  have hc := slotCheck basis later base e x hseq
  have ha : e ∈ allowed := placed_member_edge_allowed basis (e,x) (by rw [← hseq]; simp)
  have hd := all_eq_true.mp edgeData e ha
  simp only [checkAt, length_map, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', all_eq_true] at hc hd
  have hw : (termOf K e x base).w ≤ base.length := by
    exact (finrank_prefix_le_slots (K := K) base allPairs).trans (countP_le_length)
  have ht := placed_length_eq_activeCount basis
  rw [← hseq, hm, length_append, length_cons] at ht
  have hcap := termOf_local_split_caps (K := K) basis e x base later hseq
  rw [stepsAfter_incident_sum,stepsAfter_incident_sum] at hcap
  have hCap : (termOf K e x base).v₁ + 1 +
       ((later.map Prod.fst).reverse.map (incident e.1)).sum ≤ 2 * degree e.1 ∧
       (termOf K e x base).v₂ + 1 +
       ((later.map Prod.fst).reverse.map (incident e.2)).sum ≤ 2 * degree e.2 := by
    simpa only [map_reverse, sum_reverse, map_map, Function.comp_def] using hcap
  clear hcap
  apply raw_bound D m e _ _ hD rfl hc.1.2
  · omega
  · omega
  · intro he
    have hg := hd.1.resolve_left (by simp [he])
    omega
  · intro he
    apply two_cap
    exact hc.2.resolve_left (by simp [he])

end Sidorenko
