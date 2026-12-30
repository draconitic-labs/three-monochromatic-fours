module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.ByContra

/-!
# A packing obstruction on 16 + k vertices

Replace zero in the Paley coloring of order 17 by k copies.
The coloring within the copies is arbitrary.
-/

@[expose] public section

namespace Packing

open Finset

def Homogeneous {V : Type} (E : V → V → Bool) (s : Finset V) : Prop :=
  ∃ c, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → E x y = c

def HasPacking {V : Type} (E : V → V → Bool) (r : ℕ) : Prop :=
  ∃ s : Fin r → Finset V, Pairwise (fun i j => Disjoint (s i) (s j)) ∧
    ∀ i, (s i).card = 4 ∧ Homogeneous E (s i)

def residue (x : Fin 17) : Bool :=
  match x.val with
  | 1 | 2 | 4 | 8 | 9 | 13 | 15 | 16 => true
  | _ => false

def paley (x y : Fin 17) : Bool := residue (y-x)

theorem paley_symm : ∀ x y, paley x y = paley y x := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem at_zero : ∀ a b c : Fin 17,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    residue b = residue a → residue c = residue a →
    residue (b-a) = residue a → residue (c-a) = residue a →
    residue (c-b) ≠ residue a := by decide +kernel

theorem paley_bound (s : Finset (Fin 17)) (h : Homogeneous paley s) : s.card ≤ 3 := by
  by_contra! e
  obtain ⟨x,a,b,c,hx,ha,hb,hc,xa,xb,xc,ab,ac,bc⟩ := three_lt_card_iff.mp e
  obtain ⟨z,h⟩ := h
  have w := at_zero (a-x) (b-x) (c-x) (sub_ne_zero.mpr xa.symm)
    (sub_ne_zero.mpr xb.symm) (sub_ne_zero.mpr xc.symm)
    (fun q => ab (by simpa only [sub_add_cancel] using congrArg (fun z => z+x) q))
    (fun q => ac (by simpa only [sub_add_cancel] using congrArg (fun z => z+x) q))
    (fun q => bc (by simpa only [sub_add_cancel] using congrArg (fun z => z+x) q))
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at w
  have r := h x hx a ha xa
  exact w ((h x hx b hb xb).trans r.symm) ((h x hx c hc xc).trans r.symm)
    ((h a ha b hb ab).trans r.symm) ((h a ha c hc ac).trans r.symm)
    ((h b hb c hc bc).trans r.symm)

abbrev Vertex (k : ℕ) := Fin 16 ⊕ Fin k
variable {k : ℕ}

def base : Vertex k → Fin 17
  | .inl i => i.succ
  | .inr _ => 0

def replace (F : Fin k → Fin k → Bool) (u v : Vertex k) : Bool :=
  match u,v with
  | .inr i, .inr j => F i j
  | _, _ => paley (base u) (base v)

theorem replace_symm (F : Fin k → Fin k → Bool) (hs : ∀ i j, F i j = F j i)
    (u v : Vertex k) : replace F u v = replace F v u := by
  cases u <;> cases v
  · exact paley_symm _ _
  · exact paley_symm _ _
  · exact paley_symm _ _
  · exact hs _ _

def copies (s : Finset (Vertex k)) := s.filter (fun x => base x = 0)

theorem needs_two (F : Fin k → Fin k → Bool) (s : Finset (Vertex k))
    (hs : s.card = 4) (h : Homogeneous (replace F) s) :
    2 ≤ (copies s).card := by
  by_contra! ht
  have inj : Set.InjOn base (s : Set (Vertex k)) := by
    intro x hx y hy e
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Fin.succ_injective _ e)
      | inr j => exact False.elim (Fin.succ_ne_zero i e)
    | inr i =>
      cases y with
      | inl j => exact False.elim (Fin.succ_ne_zero j e.symm)
      | inr j =>
        exact card_le_one_iff.mp (show (copies s).card ≤ 1 from Nat.le_of_lt_succ ht)
          (mem_filter.mpr ⟨hx,rfl⟩) (mem_filter.mpr ⟨hy,rfl⟩)
  have hh : Homogeneous paley (s.image base) := by
    obtain ⟨c,hc⟩ := h
    refine ⟨c, ?_⟩
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have q := hc a ha b hb (fun e => ne (congrArg base e))
    cases a <;> cases b
    · exact q
    · exact q
    · exact q
    · exact False.elim (ne rfl)
  have bad := paley_bound _ hh
  rw [card_image_of_injOn inj, hs] at bad
  exact absurd bad (by decide)

theorem packing_bound (F : Fin k → Fin k → Bool) (r : ℕ)
    (h : HasPacking (replace F) r) : 2*r ≤ k := by
  obtain ⟨s,hd,hs⟩ := h
  have pair : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => copies (s i)) := by
    intro i _ j _ ne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hd ne)
  have covers : (univ.biUnion fun i => copies (s i)) ⊆
      (univ.image (Sum.inr : Fin k → Vertex k)) := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    cases x with
    | inl j => exact False.elim (Fin.succ_ne_zero j (mem_filter.mp hx).2)
    | inr j => exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  calc
    2*r = ∑ _ : Fin r, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (copies (s i)).card :=
      sum_le_sum fun i _ => needs_two F _ (hs i).1 (hs i).2
    _ = (univ.biUnion fun i => copies (s i)).card := (card_biUnion pair).symm
    _ ≤ (univ.image (Sum.inr : Fin k → Vertex k)).card := card_le_card covers
    _ ≤ (univ : Finset (Fin k)).card := card_image_le
    _ = k := by simp

theorem lower (r : ℕ) (hr : 0 < r) :
    ∃ E : Vertex (2*r-1) → Vertex (2*r-1) → Bool,
      (∀ x y, E x y = E y x) ∧ ¬ HasPacking E r := by
  refine ⟨replace (fun _ _ => false),replace_symm _ (fun _ _ => rfl),?_⟩
  intro h
  have := packing_bound _ _ h
  omega

theorem twenty_one :
    Fintype.card (Vertex 5) = 21 ∧
      ∃ E : Vertex 5 → Vertex 5 → Bool, (∀ x y, E x y = E y x) ∧ ¬ HasPacking E 3 :=
  ⟨by simp [Vertex], lower 3 (by decide)⟩

end Packing
