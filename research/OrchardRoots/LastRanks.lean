import EarlierLines

/-!
# Omitting both kinds of marks in the last part of a pencil interval
-/

namespace OrchardRoots.Gap
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Listed Uniform Reads Rectangle near rate)
open History (position position_mono position_inj position_lt)
variable {g d i f : ℕ} {F : Tests (Fin i)} {H Y Z : Finset ℝ²} {q : ℝ²}

variable {P : Partition S T v m y}
open Window (single_class class_near)

def band (T V : Finset Line) (v : Line → ℝ) (y : Line → ℝ²) (d : ℕ) (l : Line) :=
  V.filter fun j => index T v y l < index T v y j + d ∧ index T v y j ≤ index T v y l

def dropped (T V : Finset Line) (v : Line → ℝ) (y x z : Line → ℝ²) (d : ℕ) (l : Line) :=
  ((band T V v y d l).image x) ∪ ((band T V v y d l).image z)

lemma band_size (p : Trio S T y x z) (o : Ordered S T h v) (P : Partition S T v m y)
    (sub : V ⊆ T) (same : ∀ l ∈ V, ∀ j ∈ V, P.key l = P.key j)
    (el : l ∈ V) (d : ℕ) : (band T V v y d l).card ≤ d := by
  let j := index T v y l
  refine le_trans (b := (Ico (j+1-d) (j+1)).card) ?_ (by rw [Nat.card_Ico];omega)
  apply card_le_card_of_injOn (index T v y)
  · intro i ei
    obtain ⟨_,b,u⟩ := mem_filter.mp ei
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr b,Nat.lt_succ_of_le u⟩
  intro i ei k ek h
  have a := (mem_filter.mp ei).1
  have b := (mem_filter.mp ek).1
  have yi := single_class P sub (same _ a _ el) a el
  have yk := single_class P sub (same _ b _ el) b el
  unfold index at h
  rw [yi,yk] at h
  exact position_inj o p.sub (p.pivot _ (sub el)).1 (sub a)
    (yi ▸ (p.pivot _ (sub a)).2) (sub b) (yk ▸ (p.pivot _ (sub b)).2) h

lemma dropped_size (p : Trio S T y x z) (o : Ordered S T h v) (P : Partition S T v m y)
    (sub : V ⊆ T) (same : ∀ l ∈ V, ∀ j ∈ V, P.key l = P.key j)
    (el : l ∈ V) (d : ℕ) : (dropped T V v y x z d l).card ≤ 2*d := by
  have c := band_size p o P sub same el d
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans c) (card_image_le.trans c))

def active (V : Finset Line) (x z : Line → ℝ²) (H : Finset ℝ²) :=
  V.filter fun j => x j ∈ H ∨ z j ∈ H

def both (T A : Finset Line) (v : Line → ℝ) (y x z : Line → ℝ²)
    (m d : ℕ) (l : Line) :=
  inputs T A v y x m d l ∪ inputs T A v y z m d l

lemma leader (p : Trio S T y x z) (o : Ordered S T h v) (P : Partition S T v m y)
    (sub : A ⊆ T) (va : V ⊆ A) (same : ∀ l ∈ V, ∀ j ∈ V, P.key l = P.key j)
    (el : l ∈ active V x z H)
    (last : ∀ j ∈ active V x z H, index T v y j ≤ index T v y l)
    (dp : 0 < d) :
    ((V.image x ∪ V.image z) ∩ H) \ dropped T V v y x z d l ⊆ both T A v y x z m d l := by
  have lv := (mem_filter.mp el).1
  have vt := va.trans sub
  intro q hq
  obtain ⟨u,w⟩ := mem_sdiff.mp hq
  obtain ⟨b,c⟩ := mem_inter.mp u
  have early (j : Line) (vj : j ∈ V) (live : x j ∈ H ∨ z j ∈ H)
      (e : j ∉ band T V v y d l) : Earlier T v y m d l j := by
    have gap : index T v y j + d ≤ index T v y l :=
      le_of_not_gt (fun t => e (mem_filter.mpr ⟨vj,t,last j (mem_filter.mpr ⟨vj,live⟩)⟩))
    have ne : j ≠ l := by rintro rfl;omega
    have r := near_rank (class_near p o P (vt lv) (vt vj) (same _ lv _ vj) ne)
    exact ⟨r.1,gap,r.2.2⟩
  rcases mem_union.mp b with a|a
  · obtain ⟨j,vj,rfl⟩ := mem_image.mp a
    have e : j ∉ band T V v y d l := fun t =>
      w (mem_union.mpr (Or.inl (mem_image_of_mem _ t)))
    exact mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_filter.mpr
      ⟨va vj,early _ vj (Or.inl c) e⟩)))
  obtain ⟨j,vj,rfl⟩ := mem_image.mp a
  have e : j ∉ band T V v y d l := fun t =>
    w (mem_union.mpr (Or.inr (mem_image_of_mem _ t)))
  exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_filter.mpr
    ⟨va vj,early _ vj (Or.inr c) e⟩)))

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.dropped_size
#print axioms OrchardRoots.Gap.leader
