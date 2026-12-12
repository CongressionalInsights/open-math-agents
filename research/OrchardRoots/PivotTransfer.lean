import CoreBasis

/-!
# A common curve covers all but few of the other marks, given scalar tests from the pivots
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
variable {Y : Finset ℝ²} {a : Fin r → ℝ}

lemma extend_motion (o : Trio B U y x z) (inY : ∀ l ∈ U, y l ∈ Y)
    (fix : Fixes B Y a) {u : B → P} (p : preserves (points B) u) (fr : Frozen (points B) a u) :
    ∃ f : P → P, Fixed.Stays U (chart ∘ x) (chart ∘ y) (chart ∘ z) f f ∧
      ∀ i, f (points B i) = u i := by
  let f : P → P := Function.extend (points B) u 0
  have inj : Function.Injective (points B) :=
    fun _ _ h => Subtype.ext (chart.injective h)
  have eq (i) : f (points B i) = u i := inj.extend_apply _ _ i
  refine ⟨f,?_,eq⟩
  intro l hl
  let i : B := ⟨x l,(o.first _ hl).1⟩
  let j : B := ⟨y l,(o.pivot _ hl).1⟩
  let k : B := ⟨z l,(o.last _ hl).1⟩
  have e := p i j k (det_zero (o.sub _ hl) (o.first _ hl).2 (o.pivot _ hl).2
    (o.last _ hl).2 (o.zy _ hl).symm)
  rw [fix u p fr j (inY l hl)] at e
  change wedge (f (points B i)) (points B k - points B j) +
    wedge (points B i - points B j) (f (points B k)) = 0
  rw [eq,eq]
  simp only [tangent,rate,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at e ⊢
  linear_combination -e

lemma mobile_if_off (d : TestList D M) (bn : B.card ≤ M) (o : Trio B U y x z)
    (inY : ∀ l ∈ U, y l ∈ Y) (fix : Fixes B Y a) (l : Sweep.Line) (hl : l ∈ U)
    (off : value (curve D a) (chart (x l)) ≠ 0) :
    Fixed.Mobile U (chart ∘ x) (chart ∘ y) (chart ∘ z) (chart (x l)) := by
  let i : B := ⟨x l,(o.first _ hl).1⟩
  have av : Available (points B) a i := by
    by_contra q
    exact off (d.covers (x := points B) (i := i) (by rwa [Fintype.card_coe]) q)
  intro v
  obtain ⟨u,p,fr,e⟩ := av v
  obtain ⟨f,s,h⟩ := extend_motion o inY fix p fr
  exact ⟨f,f,s,(h i).trans e⟩

def Outside (B Y : Finset ℝ²) (G : Curve) (l : Sweep.Line) :=
  (∃ q ∈ Y, q ∈ l) ∧ ∃ p ∈ B, p ∈ l ∧ value G (chart p) ≠ 0

lemma pick_trio (sub : ∀ l ∈ U, l ∈ four B) {P : ℝ² → Prop}
    (all : ∀ l ∈ U, (∃ q ∈ Y, q ∈ l) ∧ ∃ p ∈ B, p ∈ l ∧ P p)
    (ys : Y ⊆ B) (onY : ∀ q ∈ Y, ¬P q) :
    ∃ x y z, Trio B U y x z ∧ (∀ l ∈ U, y l ∈ Y) ∧ ∀ l ∈ U, P (x l) := by
  have one (l) (hl : l ∈ U) :
      ∃ p q s, p ∈ B ∧ p ∈ l ∧ q ∈ Y ∧ q ∈ l ∧ s ∈ B ∧ s ∈ l ∧ p ≠ q ∧ s ≠ q ∧ p ≠ s ∧
        P p := by
    obtain ⟨⟨q,hq,ql⟩,p,hp,pl,e⟩ := all l hl
    have pq : p ≠ q := fun w => onY q hq (w ▸ e)
    let W := B.filter fun p => p ∈ l
    have sz : W.card = 4 := four_points (sub _ hl)
    have lt : ({p,q} : Finset ℝ²).card < W.card :=
      (card_insert_le ..).trans_lt (by rw [card_singleton,sz];decide)
    obtain ⟨s,hs,ns⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert,mem_singleton,not_or] at ns
    obtain ⟨hb,sl⟩ := mem_filter.mp hs
    exact ⟨p,q,s,hp,pl,hq,ql,hb,sl,pq,ns.2,Ne.symm ns.1,e⟩
  choose! x y z h using one
  refine ⟨x,y,z,⟨sub,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> intro l hl <;>
    obtain ⟨p,j,q,k,s,t,e,f,b,w⟩ := h l hl
  · exact ⟨ys q,k⟩
  · exact ⟨p,j⟩
  · exact ⟨s,t⟩
  · exact e
  · exact f
  · exact b
  · exact q
  exact w

lemma make_trio (sub : ∀ l ∈ U, l ∈ four B) {G : Curve} (all : ∀ l ∈ U, Outside B Y G l)
    (ys : Y ⊆ B) (onY : ∀ q ∈ Y, value G (chart q) = 0) :
    ∃ x y z, Trio B U y x z ∧ (∀ l ∈ U, y l ∈ Y) ∧ ∀ l ∈ U, value G (chart (x l)) ≠ 0 := by
  exact pick_trio (P := fun p => value G (chart p) ≠ 0) sub all ys
    (fun q h f => f (onY q h))

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.mobile_if_off
#print axioms OrchardRoots.Freeze.make_trio
