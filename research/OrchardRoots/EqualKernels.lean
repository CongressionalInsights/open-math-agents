import PassReading

/-!
# On the retained lines all three nonpivot marks have the same kernel
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}
variable {Y : Finset ℝ²} {a : Fin r → ℝ} {p : ↥B} {H : Sweep.Line}

abbrev Test (B : Finset ℝ²) := Set (↥B → P)

def kernelAt (B : Finset ℝ²) (a : Fin r → ℝ) (p : ℝ²) : Test B :=
  {u | Admits (points B) a u ∧ ∀ i : B, (i:ℝ²) = p → u i = 0}

lemma ker_at_point {u : ↥B → P} :
    u ∈ kernelAt B a p ↔ Admits (points B) a u ∧ u p = 0 := by
  refine ⟨fun f => ⟨f.1,f.2 _ rfl⟩,fun e => ⟨e.1,?_⟩⟩
  intro i g
  rw [Subtype.ext g,e.2]

def Other (B : Finset ℝ²) (L : Sweep.Line) (q p : ℝ²) :=
  p ∈ B ∧ p ∈ L ∧ p ≠ q

lemma kernel_subset (l : L ∈ four B) (reg : Regular B a L) (fix : Fixes B Y a)
    {q b c : ℝ²} (qy : q ∈ Y) (qb : q ∈ B) (ql : q ∈ L)
    (pb : Other B L q b) (cl : c ∈ L) :
    kernelAt B a b ⊆ kernelAt B a c := by
  intro u t
  let p : B := ⟨b,pb.1⟩
  let v : B := ⟨q,qb⟩
  have ne : p ≠ v := fun e => pb.2.2 (congrArg Subtype.val e)
  refine ⟨t.1,?_⟩
  intro i h
  apply transfer (p := p) (q := v) l reg pb.2.1 ql ne t.1 (t.2 _ rfl) (fix u t.1.1 t.1.2 v qy)
  rwa [h]

theorem kernels (l : L ∈ four B) (reg : Regular B a L) (fix : Fixes B Y a)
    {q b c : ℝ²} (qy : q ∈ Y) (qb : q ∈ B) (ql : q ∈ L)
    (pb : Other B L q b) (pc : Other B L q c) :
    kernelAt B a b = kernelAt B a c :=
  Set.Subset.antisymm (kernel_subset l reg fix qy qb ql pb pc.2.1)
    (kernel_subset l reg fix qy qb ql pc pb.2.1)

def Class (B : Finset ℝ²) (a : Fin r → ℝ) (Y : Finset ℝ²) (K : Test B) (l : Sweep.Line) :=
  ∀ q ∈ Y, q ∈ l → ∀ b, Other B l q b → kernelAt B a b = K

lemma one_class (l : L ∈ four B) (reg : Regular B a L) (fix : Fixes B Y a) (ys : Y ⊆ B)
    (h : touches Y L) : ∃ K, Class B a Y K L := by
  obtain ⟨q,qy,ql⟩ := h
  have one (q p : ℝ²) : ∃ b, Other B L q b ∧ Other B L p b := by
    have lt : ({q,p} : Finset ℝ²).card < (B.filter fun z => z ∈ L).card :=
      (card_insert_le ..).trans_lt (by rw [card_singleton,four_points l];decide)
    obtain ⟨b,hb,nb⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨bb,bl⟩ := mem_filter.mp hb
    simp only [mem_insert,mem_singleton,not_or] at nb
    exact ⟨b,⟨bb,bl,nb.1⟩,bb,bl,nb.2⟩
  obtain ⟨p,hp,_⟩ := one q q
  refine ⟨kernelAt B a p,?_⟩
  intro y hy yl b hb
  obtain ⟨z,j,k⟩ := one q y
  exact (kernels l reg fix hy (ys hy) yl hb k).trans
    (kernels l reg fix qy (ys qy) ql j hp)

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.one_class
