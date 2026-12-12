import SweepCore
import RootTransfer

/-!
# A bound at one finite size propagates to larger Erdős configurations
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Erdos101

abbrev Line := AffineSubspace ℝ ℝ²
abbrev four (S : Finset ℝ²) := linesWithPointsFor 4 (S : Set ℝ²)
abbrev extremal := Erdos101.numLinesWithFourPointMax

def marks (S : Finset ℝ²) (L : Line) := (S.filter fun p => p ∈ L).image chart

variable {S : Finset ℝ²} {T : Finset Line} {m n t : ℕ}

lemma mark_mem {L : Line} {p : ℝ²} (hp : p ∈ S) : chart p ∈ marks S L ↔ p ∈ L := by
  simp only [marks,mem_image,mem_filter,EmbeddingLike.apply_eq_iff_eq]
  simp [hp]

theorem four_cover (cap : NonCollinearFor 5 (S : Set ℝ²)) (mp : 0 < m) (mn : m ≤ S.card)
    (sub : ∀ l ∈ T, l ∈ four S) :
    Nonempty (Cover (S.image chart) T (marks S) 4 m) := by
  have h := cap_chart cap Subset.rfl
  apply plane h mp (by rw [card_image_of_injective _ chart.injective];exact mn)
  intro L hL
  obtain ⟨⟨a,ha,b,hb,ne,eq⟩,_⟩ := sub L hL
  refine ⟨image_mono _ (filter_subset ..),chart a,mem_image_of_mem _ ha,
    chart b,mem_image_of_mem _ hb,chart.injective.ne ne,?_⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  apply line_chart
  rw [eq]
  exact (mem_filter.mp hp).2

lemma bound_by_max (cap : NonCollinearFor 5 (S : Set ℝ²))
    (sub : ∀ l ∈ T, l ∈ four S) : T.card ≤ extremal S.card := by
  have h := four_lines_finite S
  refine (card_le_card (t := h.toFinset) (fun l hl => h.mem_toFinset.mpr (sub l hl))).trans ?_
  rw [←Set.ncard_eq_toFinset_card _ h]
  unfold extremal Erdos101.numLinesWithFourPointMax
  apply le_csSup
  · refine ⟨S.card*(S.card-1),?_⟩
    rintro b ⟨U,sz,fin,_,rfl⟩
    let W := fin.toFinset
    have e : (W : Set ℝ²) = U := fin.coe_toFinset
    have c : W.card = S.card := (Set.ncard_eq_toFinset_card U fin).symm.trans sz
    have hf := four_lines_finite W
    have d := pair_bound (S := W) (A := hf.toFinset) (fun _ hL => hf.mem_toFinset.mp hL)
    rw [←e,Set.ncard_eq_toFinset_card _ hf,←c]
    change hf.toFinset.card ≤ _
    omega
  exact ⟨(S : Set ℝ²),Set.ncard_coe_finset _,S.finite_toSet,cap,rfl⟩

lemma restriction (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : ∀ l ∈ T, l ∈ four S)
    {B : Finset Pt} (b : B ⊆ S.image chart) (sz : B.card ≤ t) (tn : t ≤ S.card)
    (inB : ∀ l ∈ T, marks S l ⊆ B) : T.card ≤ extremal t := by
  have bs : B.image chart.symm ⊆ S := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (b hx)
    simpa using hq
  obtain ⟨U,bu,us,szU⟩ := exists_subsuperset_card_eq bs (card_image_le.trans sz) tn
  rw [←szU]
  apply bound_by_max (cap.subset us)
  intro l hl
  apply mem_after_restriction us (sub l hl)
  intro p hp top
  exact bu (mem_image.mpr ⟨chart p,inB _ hl ((mark_mem hp).mpr top),chart.symm_apply_apply p⟩)

/-- One test size controls all larger sizes. No extraction outside the original set. -/
theorem transfer (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : ∀ l ∈ T, l ∈ four S)
    (mp : 0 < m) (sm : 13*m ≤ t) (tn : t ≤ S.card) :
    T.card*m^2 ≤ 5*S.card^2*extremal t := by
  obtain ⟨V⟩ := four_cover cap mp (by omega) sub
  have each (b : Box) (_ : b ∈ T.image V.index) :
      (T.filter fun l => V.index l = b).card ≤ extremal t := by
    refine restriction cap (fun _ h => sub _ (mem_filter.mp h).1)
      (V.inside b) ((V.size b).trans sm) tn ?_
    intro l hl
    obtain ⟨h,e⟩ := mem_filter.mp hl
    exact e ▸ V.all l h
  have q := sum_le_sum each
  rw [←card_eq_sum_card_image,sum_const,smul_eq_mul] at q
  have z := V.number
  rw [card_image_of_injective _ chart.injective] at z
  refine (Nat.mul_le_mul_right _ q).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ z

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.four_cover
#print axioms OrchardRoots.Sweep.transfer
