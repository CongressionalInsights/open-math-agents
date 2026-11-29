import FormalConjectures.GreensOpenProblems.«69»

/-! Agreement of projective evaluation ratios in a pencil of cubics.
The indices counted are actual distinct ordered endpoint pairs. -/
namespace PinnedTriples
open Finset Green69 MvPolynomial
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev Form := MvPolynomial (Fin 2) ℝ
noncomputable def valAt (F : Form) (p : Point) := eval ![p.1,p.2] F
noncomputable def hits (P : Finset Point) (F : Form) := P.filter fun p => valAt F p = 0

theorem member_agreement (P : Finset Point) (E : Finset (Point × Point))
    (ends : E ⊆ P ×ˢ P) (F G : Form)
    (agree : ∀ e ∈ E, valAt F e.1 * valAt G e.2 = valAt G e.1 * valAt F e.2) :
    ∃ H : Form, (H = F ∨ ∃ t : ℝ, H = G - t • F) ∧
      E.card ≤ 2*P.card*(hits P H).card := by
  classical
  let form (p : Point) := G - (valAt G p / valAt F p) • F
  let candidates := insert F (P.image form)
  obtain ⟨H,hH,largest⟩ := exists_max_image candidates (fun f => (hits P f).card)
    (insert_nonempty ..)
  have boundF := largest F (mem_insert_self ..)
  have bound (p) (hp : p ∈ P) := largest (form p) (mem_insert_of_mem (mem_image_of_mem form hp))
  have cover : E ⊆ ((hits P F) ×ˢ P) ∪ P.biUnion (fun p => {p} ×ˢ hits P (form p)) := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_product.mp (ends he)
    by_cases hz : valAt F e.1 = 0
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨ha,hz⟩,hb⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨e.1,ha,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hb,?_⟩⟩⟩
      have eq := agree e he
      simp only [valAt,form,map_sub,smul_eq_C_mul,map_mul,eval_C]
      change valAt G e.2 - (valAt G e.1 / valAt F e.1) * valAt F e.2 = 0
      field_simp [hz]
      linarith only [eq]
  have rows : (P.biUnion fun p => {p} ×ˢ hits P (form p)).card ≤ P.card*(hits P H).card := by
    calc
      _ ≤ ∑ p ∈ P, ({p} ×ˢ hits P (form p)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, (hits P H).card := sum_le_sum (fun p hp => by simpa using bound p hp)
      _ = _ := by simp
  have edges := (card_le_card cover).trans (card_union_le ..)
  rw [card_product] at edges
  have first := Nat.mul_le_mul_right P.card boundF
  refine ⟨H,?_,by nlinarith only [edges,rows,first]⟩
  rcases mem_insert.mp hH with h | h
  · exact Or.inl h
  · obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact Or.inr ⟨_,rfl⟩

theorem pencil_agreement (P : Finset Point) (E : Finset (Point × Point))
    (ends : E ⊆ P ×ˢ P) (F G : Form) (hn : F ≠ 0) (ind : ∀ t : ℝ, G ≠ t • F)
    (degF : F.totalDegree ≤ 3) (degG : G.totalDegree ≤ 3)
    (agree : ∀ e ∈ E, valAt F e.1 * valAt G e.2 = valAt G e.1 * valAt F e.2) :
    ∃ S ⊆ P, E.card ≤ 2*P.card*S.card ∧ OnCubic S := by
  classical
  obtain ⟨H,mem,bound⟩ := member_agreement P E ends F G agree
  refine ⟨hits P H,filter_subset ..,bound,H,?_,?_,fun _ hp => (mem_filter.mp hp).2⟩
  · rcases mem with rfl | ⟨t,rfl⟩
    · exact hn
    · exact sub_ne_zero.mpr (ind t)
  · rcases mem with rfl | ⟨t,rfl⟩
    · exact degF
    · exact (totalDegree_sub ..).trans (max_le degG ((totalDegree_smul_le ..).trans degF))

/-- In particular a pencil for which every member meets the base support
in at most nine points certifies at most 18 times the support size in pairs. -/
theorem bounded_agreement (P : Finset Point) (E : Finset (Point × Point))
    (ends : E ⊆ P ×ˢ P) (F G : Form)
    (agree : ∀ e ∈ E, valAt F e.1 * valAt G e.2 = valAt G e.1 * valAt F e.2)
    (base : (hits P F).card ≤ 9) (members : ∀ t : ℝ, (hits P (G-t • F)).card ≤ 9) :
    E.card ≤ 18*P.card := by
  obtain ⟨H,mem,bound⟩ := member_agreement P E ends F G agree
  have small : (hits P H).card ≤ 9 := by
    rcases mem with rfl | ⟨t,rfl⟩
    · exact base
    · exact members t
  exact (bound.trans (Nat.mul_le_mul_left _ small)).trans_eq (by ring)

/-- Positive original-scale agreement yields the linear-size conclusion of
Green's extraction predicate. The ambient set can be any nonempty size. -/
theorem linear_capture (P : Finset Point) (pos : P.Nonempty) (β : ℝ)
    (E : Finset (Point × Point)) (dense : β*(P.card : ℝ)^2 ≤ E.card)
    (ends : E ⊆ P ×ˢ P) (F G : Form) (hn : F ≠ 0) (ind : ∀ t : ℝ, G ≠ t • F)
    (degF : F.totalDegree ≤ 3) (degG : G.totalDegree ≤ 3)
    (agree : ∀ e ∈ E, valAt F e.1 * valAt G e.2 = valAt G e.1 * valAt F e.2) :
    ∃ S ⊆ P, β/2*P.card ≤ S.card ∧ OnCubic S := by
  obtain ⟨S,sub,sz,on⟩ := pencil_agreement P E ends F G hn ind degF degG agree
  refine ⟨S,sub,?_,on⟩
  have npos : 0 < (P.card : ℝ) := by exact_mod_cast pos.card_pos
  apply (mul_le_mul_iff_left₀ npos).mp
  have bound : (E.card : ℝ) ≤ 2*(P.card : ℝ)*S.card := by exact_mod_cast sz
  linarith only [dense,bound]

end PinnedTriples
#print axioms PinnedTriples.pencil_agreement
#print axioms PinnedTriples.linear_capture
#print axioms PinnedTriples.bounded_agreement
