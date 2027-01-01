/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Revised January 1, 2027. Union-span discount and all-slot accounting. Apache-2.0. See LICENSE and NOTICE. -/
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

/-- Pay the overlap from earlier slots even on a defect. This lets
us use the dimension of the union span rather than the sum of ranks. -/
def discount (t : Term) : Int := if t.step.kind.nondef then 0 else t.pi

theorem fee_le (D m : Nat) (t : Term) :
    fee D m t ≤ raw D m t - discount t + (t.pi : Int) := by
  cases h : t.step.kind <;> simp [fee,h,discount,terminal,Kind.nondef]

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


theorem raw_bound (D m : Nat) (e : Pair) (t : Term) (ls bs : List Pair)
    (hD : m + 6 ≤ D) (he : t.step.edge = e)
    (hw : t.w ≤ bs.length)
    (hc : goodSlot m bs e ls)
    (hv : t.v₁ + t.v₂ ≤ cover e bs + t.pi) :
    raw D m t - discount t + (out t.step ls : Int) + extra D m t ≤ bill D m e ls := by
  have hb : (same e ls : Int) = bill D m e ls := rfl
  have hη (a : Point) : (fun f => incident a f) = incident a := rfl
  have heq (a : Point) : deg ls a = (ls.map (incident a)).sum := by
    rw [deg,countP_eq_map_indicator]; rfl
  unfold goodSlot at hc
  rw [heq,heq] at hc
  cases hk : t.step.kind with
  | global => simpa [raw, out, charge, weight, hk, he, extra,discount, Kind.nondef, same] using hb.le
  | quiet =>
    simp [raw, out, charge, weight, hk, extra, discount, Kind.nondef]
    omega
  | left | right =>
    simp only [raw,out,charge,weight,hk,he,extra,discount,Kind.nondef,Bool.false_eq_true,↓reduceIte,
      bonus,hη]
    omega
  | both =>
    simp only [raw,out,charge,weight,hk,he,extra,discount,Kind.nondef,terminal,map_sum_add,
      Bool.false_eq_true,↓reduceIte,bonus]
    omega

theorem raw_placed (D m : Nat) (basis : Pair → Option (V × V))
    (base later : List (Entry V)) (e : Pair) (x : V)
    (hseq : later ++ (e,x)::base = placed basis)
    (hD : m + 6 ≤ D) (hm : placedActiveCount basis = m) :
    raw D m (termOf K e x base) - discount (termOf K e x base) +
       (out (termOf K e x base).step (later.map Prod.fst).reverse : Int) +
       extra D m (termOf K e x base) ≤ bill D m e (later.map Prod.fst).reverse := by
  have hc := slotCheck basis later base e x hseq
  rw [hm] at hc
  apply raw_bound D m e _ _ _ hD rfl _ hc
  · have h1 := finrank_prefix_le_slots (K := K) base
      (fun f => touches e.1 f || touches e.2 f)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (spanPrefix K (touches e.1) base) (spanPrefix K (touches e.2) base)
    rw [prefix_union] at h1
    rw [cover,countP_reverse,countP_map]
    simp only [termOf,Function.comp_def]
    exact le_trans h2.ge (Nat.add_le_add_right h1 _)
  · rw [length_reverse,length_map]
    exact (finrank_prefix_le_slots (K := K) base allPairs).trans countP_le_length

end Sidorenko
