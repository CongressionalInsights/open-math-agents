import Physical
import Roots

/-!
# Aligned joins with a bounded degree conclusion

This is the degree relaxation of the second hypothesis of the sparse
pairing reduction. It suffices to make its first hypothesis alone imply
the original statement of Erdős 101.
-/
namespace OrchardRoots
open Finset Green69 OMA.R_Green69_green_69_R1_H2_R1
open scoped Classical

namespace Motion

theorem aligned_curve (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A : Finset P) (T : Finset Line) (p : Marks),
      N ≤ A.card → AtMostOnLine k A → Marked A T p →
      ∀ S ⊆ T, δ * (A.card : ℝ)^2 ≤ S.card →
      ∀ (j : Fin 3) (F : Finset (Line → Line)), k+3 ≤ F.card →
      (∀ f ∈ F, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
        ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) →
      (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) →
      Capture A A.card d c := by
  obtain ⟨d,c,hc,N,get⟩ := table_curve (Fin (k+3)) k hk (by simp) δ hδ
  refine ⟨d,c,hc,N,?_⟩
  intro A T p hn cap marks S st dense j F num valid sep
  obtain ⟨e⟩ : Nonempty (Fin (k+3) ↪ ↥F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using num)
  let f := fun i => (e i).val
  have mem (i) : f i ∈ F := (e i).property
  have good (i) : parallelLists T S p j (f i) := by
    obtain ⟨hh,hh'⟩ := valid (f i) (mem i)
    exact ⟨fun u hu => ⟨(hh u hu).1,(hh u hu).2.2⟩,hh'⟩
  have diff (u) (hu : u ∈ S) : Function.Injective (fun i => f i u) :=
    fun i l h => e.injective (Subtype.ext (sep _ (mem i) _ (mem l) u hu u hu h))
  obtain ⟨x,z,y,s,o⟩ := joins_to_table (0 : Fin (k+3)) marks st f good diff
  exact get hn le_rfl (capped_of_green cap) o dense

end Motion

theorem bounded_of_pairing (h : H1) (k : ℕ) (hk : 3 ≤ k) : BoundedCapture k := by
  intro δ hδ
  have p : 0 < k := by omega
  have pr : 0 < (k : ℝ) := by exact_mod_cast p
  obtain ⟨γ,hg,N,amplify⟩ :=
    many_partners h k hk (3*(k+3)) (δ / (k : ℝ)^2) (by positivity)
  obtain ⟨d,c,hc,M,get⟩ := Motion.aligned_curve k p γ hg
  refine ⟨d,c,hc,max N M,?_⟩
  intro A hn cap many
  obtain ⟨T,he,ht⟩ := rich_line_bound A k cap
  obtain ⟨p,marks⟩ := mark_lines A T he
  have dense : δ / (k : ℝ)^2 * (A.card : ℝ)^2 ≤ T.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (k : ℝ)^2)]
    exact many.trans (by exact_mod_cast ht)
  obtain ⟨S,st,hs,F,hF,aligned,sep⟩ :=
    amplify A T p ((le_max_left ..).trans hn) cap dense marks
  obtain ⟨j,G,gf,hG,good⟩ := common_pivot (k+3) p T S F hF aligned
  exact get A T p ((le_max_right ..).trans hn) cap marks S st hs j G hG good
    (fun f hf g h => sep f (gf hf) g (gf h))

theorem erdos_of_pairing (h : OMA.R_Green69_green_69_R1_H2_R1.H1) :
    type_of% @Erdos101.erdos_101 :=
  erdos_of_weak_four (bounded_of_pairing h 4 (by decide))

#print axioms Motion.aligned_curve
#print axioms bounded_of_pairing
#print axioms erdos_of_pairing
end OrchardRoots
