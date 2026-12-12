import RichSections
import LinkMass
import LinkCurve

/-!
# Choosing one rich section through actual links for every popular pivot pair
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


variable {k m d D n : ℕ} {L : Latin} {A B : Finset P} {w : P × P}

def abscissae (x : P × P) : P := (x.1.1,x.2.1)

def tracePairs (A B : Finset P) := (A ×ˢ A).filter fun x => abscissae x ∈ B

lemma trace_le (cap : Capped A k) (B : Finset P) :
    (tracePairs A B).card ≤ B.card * k^2 := by
  refine group_bound abscissae B (fun _ h => (mem_filter.mp h).2) ?_
  intro p _ S sub same
  let V (x : ℝ) := A.filter fun u => u.1 = x
  have ub : S ⊆ V p.1 ×ˢ V p.2 := by
    intro a ha
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp (sub ha)).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨i,(show (abscissae a).1 = p.1 from congrArg Prod.fst (same a ha))⟩,
      mem_filter.mpr ⟨j,(show (abscissae a).2 = p.2 from congrArg Prod.snd (same a ha))⟩⟩
  apply (card_le_card ub).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (Spatial.vertical_bound cap _) (Spatial.vertical_bound cap _)

def selected (L : Latin) (w : P × P) (B : Finset P) :=
  (sources L w).filter fun x => abscissae x ∈ B

lemma source_inside (rows : L.A ⊆ A) :
    sources L w ⊆ A ×ˢ A :=
  (filter_subset ..).trans (product_subset_product rows rows)

lemma selected_inside (rows : L.A ⊆ A) :
    selected L w B ⊆ tracePairs A B :=
  fun _ h => mem_filter.mpr ⟨source_inside rows (mem_filter.mp h).1,(mem_filter.mp h).2⟩

def Linked (L : Latin) (d : ℕ) :=
  ∀ w : P × P, ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧
    ∀ x ∈ sources L w, value f (abscissae x) = 0

lemma from_joins (m : ℕ) : ∃ d : ℕ, ∀ {L : Latin} {F G : Curve},
    F.totalDegree ≤ m → G.totalDegree ≤ m →
    (∀ t ∈ L.T, value F t.1 = 0 ∧ value G t.2.2 = 0 ∧ proper F (X 0) G t) →
    Linked L d := by
  obtain ⟨d,h⟩ := joint_equation m
  refine ⟨d,?_⟩
  intro L F G df dg good w
  obtain ⟨f,nf,ef,e⟩ := h F G df dg (mark (X 0) w.1) (mark (X 0) w.2)
  refine ⟨f,nf,ef,?_⟩
  intro a ha
  obtain ⟨r,_,p,q⟩ := (mem_filter.mp ha).2
  obtain ⟨u,j,k⟩ := good _ p
  obtain ⟨v,_,l⟩ := good _ q
  exact e (mark F a.1,mark F a.2,mark G r)
    ⟨k,l,⟨u,rfl⟩,⟨v,rfl⟩,⟨j,rfl⟩⟩

lemma pick_section (rows : L.A ⊆ A) (linked : Linked L d)
    (h : (sources L w).Nonempty) : ∃ B : Finset P, Section (A.image Prod.fst) d B ∧
      (sources L w).card ≤ d * (selected L w B).card := by
  obtain ⟨f,nf,df,s⟩ := linked w
  obtain ⟨C,ec,good,covers⟩ := Erdos101SecantComponents.component_cover nf
  let B := sectionPts (A.image Prod.fst)
  let E := fun g => selected L w (B g)
  have covered : sources L w ⊆ C.biUnion E := by
    intro x hx
    obtain ⟨g,hg,hv⟩ := covers (WithLp.toLp 2 (atPt (abscissae x))) (s x hx)
    obtain ⟨a,b⟩ := mem_product.mp (source_inside rows hx)
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨hx,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image.mpr ⟨_,a,rfl⟩,mem_image.mpr ⟨_,b,rfl⟩⟩,hv⟩⟩⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp (covered hx)
  obtain ⟨g,hg,top⟩ := C.exists_max_image (fun g => (E g).card) ⟨i,hi⟩
  refine ⟨B g,⟨g,(good g hg).1,(good g hg).2.trans df,rfl⟩,?_⟩
  refine (card_le_card covered).trans <| card_biUnion_le.trans <| (sum_le_sum top).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (ec.trans df)

lemma rich_picks (rows : L.A ⊆ A) (linked : Linked L d)
    (cap : Capped A k) (np : 0 < n) (h : w ∈ largePairs L n D) :
    ∃ B : Finset P, Section (A.image Prod.fst) d B ∧
      n ≤ (D*d*k^2) * B.card ∧ (sources L w).card ≤ d * (selected L w B).card := by
  have le := (mem_filter.mp h).2
  obtain ⟨B,s,b⟩ := pick_section (w := w) rows linked (card_pos.mp (Nat.pos_of_mul_pos_left
    (np.trans_le le)))
  refine ⟨B,s,?_,b⟩
  have c := (card_le_card (selected_inside (w := w) (B := B) rows)).trans (trace_le cap B)
  exact le.trans ((Nat.mul_le_mul_left D (b.trans (Nat.mul_le_mul_left _ c))).trans_eq (by ring))

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.from_joins
#print axioms OrchardRoots.Cross.rich_picks
