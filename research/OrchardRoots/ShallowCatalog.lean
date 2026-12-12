import ZoneFamily

/-!
# One catalog covers all pivot directions near an arbitrary reference
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}

open History (Partition Ordered Trio Marked zone position position_inj)
open Window (inZone sample size_sample zoneRate)
open Gap (Earlier index)
variable {X G : Finset ℝ²} {A₀ V₀ : Finset Line}
   {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ} {g K : ℕ}
   {P : Partition S T v m y} {c : Box}

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}

open Band (above Near Fits)
variable {Q : Finset ℝ²} {𝓕 : Finset (Finset ℝ²)} {j₁ j₂ : Line}


def Library (Q : Finset ℝ²) (h : ℝ) (a : ℝ²) (d m : ℕ)
    (𝓕 : Finset (Finset ℝ²)) :=
  𝓕.card ≤ 80000*(Q.card+1)*(26*m+d+1) ∧
    (∀ X ∈ 𝓕, X.card ≤ Belt.listCap (26*m)) ∧
    ∀ (p : ℝ²) (s t : ℝ),
      Near (relative h 1 a) Q d s p →
      Belt.dist (seen h Q p s) (seen h Q p t) ≤ 26*m →
      ∃ P ∈ 𝓕, ∃ Y ∈ 𝓕, seen h Q p s ∆ seen h Q p t ⊆ P ∪ Y

lemma same_sign (h : ℝ) (a : ℝ²) (Q : Finset ℝ²) (s : ℝ) (p : ℝ²) :
    above (relative h 1 a) Q s p = seen h Q p s := along_paint h a Q p s

lemma library (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : Q ⊆ S)
    (a : ℝ²) (d m : ℕ) : ∃ 𝓕, Library Q h a d m 𝓕 := by
  obtain ⟨𝓕,n,sz,w⟩ := Belt.segment_catalog
    ((Zone.relative_inj u one_ne_zero a).mono (coe_subset.mpr sub))
    ((Zone.relative_cap cap one_ne_zero a h).subset sub) (26*m) d
  refine ⟨𝓕,n,sz,?_⟩
  rintro p s t ⟨ρ,es⟩ et
  have v := w (x := along h a p s) (y := along h a p t) (s := ρ)
  rw [along_paint,along_paint,
    show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..] at v
  rw [same_sign] at es
  exact v et es

lemma short_cover (lib : Library Q h a d m 𝓕) (u : Good S h) (sub : Q ⊆ S)
    (tr : Trio S T y x z) (o : Ordered S T h v) (vt : V ⊆ T)
    (near : Shallow S T h v a d) (short : Short S V h v a y m)
    (hit : ∀ l ∈ V, x l ∈ Q)
    (same : ∀ j ∈ V, ∀ l ∈ V, y j = y l) (el : l ∈ V) (ek : k ∈ V)
    (w : ∀ q ∈ X, ∃ j ∈ V, q = x j ∧ v l < v j ∧ v j < v k) :
    ∃ P ∈ 𝓕, ∃ Y ∈ 𝓕, X ⊆ P ∪ Y := by
  have al := tr.pivot _ (vt el)
  have ne := near l (vt el) _ al.1 al.2
  have e := short l el k ek
  rw [same k ek l el] at e
  have b := (Band.shrink (Band.shrink_above _ sub _ _) (Band.shrink_above _ sub _ _)).trans e
  rw [same_sign,same_sign] at b
  obtain ⟨P,ep,Y,ey,all⟩ := lib.2.2 _ _ _ (ne.reduce sub) b
  refine ⟨P,ep,Y,ey,?_⟩
  intro q i
  obtain ⟨j,ej,rfl,s,t⟩ := w q i
  have ej' := vt ej
  have eq := o _ ej' _ (tr.pivot _ ej').1 (tr.pivot _ ej').2 _
    (tr.first _ ej').1 (tr.first _ ej').2
  have n := tr.xy _ ej'
  rw [same j ej l el] at eq n
  exact all (strict_cross u al.1 (tr.first _ ej').1 n eq s t (hit j ej))

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.library
#print axioms OrchardRoots.Broad.short_cover
