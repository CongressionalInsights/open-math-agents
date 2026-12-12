import PivotCover

/-!
# A fixed-size tuple of scalar readings from an arbitrary set of pivots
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
variable {Y : Finset ℝ²}

def touches (Y : Finset ℝ²) (l : Sweep.Line) := ∃ p ∈ Y, p ∈ l

def all_on (S : Finset ℝ²) (G : Curve) (l : Sweep.Line) :=
  ∀ p ∈ S, p ∈ l → value G (chart p) = 0

lemma trim_outside (core : Core S T C m L B U) {G : Curve}
    (hit : ∀ l ∈ U, touches Y l) (few : 2*C*(U.filter (Outside B Y G)).card < m^2) :
    ∃ V ⊆ U, m^2 ≤ 2*C*V.card ∧ ∀ l ∈ V, all_on S G l := by
  let V := U.filter fun l => ¬Outside B Y G l
  refine ⟨V,filter_subset ..,?_,?_⟩
  · have q := core.dense
    rw [←card_filter_add_card_filter_not (s := U) (Outside B Y G),mul_add] at q
    unfold V
    rw [mul_assoc] at few ⊢
    omega
  intro l hl p hp e
  obtain ⟨lu,no⟩ := mem_filter.mp hl
  by_contra off
  exact no ⟨hit l lu,p,(core.all l lu).2 p hp e,e,off⟩

lemma dense_patch (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : ∀ l ∈ T, l ∈ four S)
    (cp : 0 < C) (mass : S.card^2 ≤ C*T.card) (mp : 0 < m) (mn : m ≤ S.card) :
    ∃ L B U, Core S T (140*C) m L B U := by
  obtain ⟨v⟩ := Sweep.four_cover cap mp mn sub
  have a : (S.image chart).card^2 ≤ C*T.card := by
    rwa [card_image_of_injective _ chart.injective]
  have f := Sweep.half v cp a
  have tn : 0 < T.card := card_pos.mpr (dense_nonempty (mp.trans_le mn) mass)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (T.filter
    (Sweep.patch (S.image chart) T (Sweep.marks S) 4 m (Sweep.budget 4 C))).card by omega)
  have g := Sweep.on_sample sub (mem_filter.mp hl).2
  rw [show Sweep.budget 4 C = 140*C by unfold Sweep.budget;ring] at g
  exact ⟨l,Sweep.actual_core g⟩

def Block (S Y : Finset ℝ²) (T : Finset Sweep.Line) (D : Finset (Rule (Fin r)))
    (C m : ℕ) (l : Sweep.Line) :=
  ∃ a : Fin r → ℝ, From Y a ∧ ∃ V ⊆ T, l ∈ V ∧ m^2 ≤ 2*C*V.card ∧
    ∀ j ∈ V, touches Y j ∧ all_on S (curve D a) j

lemma block_of_core (core : Core S T C m L B U) (ys : Y ⊆ S)
    (hit : ∀ l ∈ T, touches Y l)
    {D : Finset (Rule (Fin (624*C)))}
    (derive : ∀ Z ⊆ B, Z.Nonempty →
      ∃ a : Fin (624*C) → ℝ, From Z a ∧
        2*C*(U.filter (Outside B Z (curve D a))).card < m^2)
    (mp : 0 < m) :
    ∃ l ∈ T, Block S Y T D C m l := by
  let Z := Y ∩ B
  have h (l) (hl : l ∈ U) : touches Z l := by
    obtain ⟨q,hq,f⟩ := hit l (core.sub hl)
    exact ⟨q,mem_inter.mpr ⟨hq,(core.all l hl).2 q (ys hq) f⟩,f⟩
  obtain ⟨p,hp,_⟩ := h _ core.here
  obtain ⟨a,f,g⟩ := derive Z inter_subset_right ⟨p,hp⟩
  obtain ⟨V,vs,w,onG⟩ := trim_outside core h g
  obtain ⟨l,hl⟩ := dense_nonempty mp w
  have vt := vs.trans core.sub
  refine ⟨l,vt hl,a,?_,V,vt,hl,w,fun j e => ⟨hit _ (vt e),onG j e⟩⟩
  intro i
  obtain ⟨q,hq,b,e⟩ := f i
  exact ⟨q,(mem_inter.mp hq).1,b,e⟩

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.dense_patch
#print axioms OrchardRoots.Freeze.block_of_core
