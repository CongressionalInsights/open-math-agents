import PlacementTable

/-!
# Seven relabelings fixing one chosen pivot per four-point line
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}

lemma realize (o : Copies S T q f w) :
    ∃ u, Layered (pool S f) T u (chart ∘ q) ∧
      Physical T u (fun i => S.image (f i)) w S.card := by
  obtain ⟨a,h,m⟩ := mark_roles o.sub o.pivot
  refine ⟨fun i => entry f (a i),fun i j ne =>
    ⟨copy_table o (m i j ne),copy_table o (m j i ne.symm)⟩,?_,?_,?_,?_,?_⟩
  · exact fun i => card_image_of_injOn (o.place i).inj
  · exact fun i => (o.place i).cap
  · exact fun i => (o.place i).distinct o.sub
  · exact fun i => (o.place i).rich
  intro i l hl b
  simp only [entry,LinearEquiv.symm_apply_apply]
  have r := h b l hl
  exact ⟨mem_image_of_mem _ r.1,(o.place i).map l hl _ r.1 r.2⟩

/-- The placement maps may carry the original labels into seven
different sets of real plane points. Only one pivot of each original
line has to stay fixed. Image lines of each record must be distinct. -/
theorem seven_placements (K : ℕ) (hp : 0 < K) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {q : Sweep.Line → ℝ²}
      {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line},
      N ≤ S.card → Copies S T q f w → K*T.card < S.card^2 := by
  obtain ⟨N,few⟩ := sparse_layers (Fin 7) (by simp) 28 7 K (by decide) (by decide) hp
  refine ⟨N,?_⟩
  intro S T q f w big o
  obtain ⟨u,d,r⟩ := realize o
  exact few big (pool_size ..) (pool_cap o) d r

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.seven_placements
