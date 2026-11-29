import LocalCharts

/-! Low raw tensor rank on many pinned original pairs implies two marked
endpoints on a single bounded-degree zero set. The threshold is the number
of monomials in just one endpoint. -/
namespace TwoHit
open Finset MvPolynomial
open scoped Classical

abbrev Plane := Fin 2 → ℝ
abbrev Powers := Fin 2 →₀ ℕ

noncomputable def feature (x : Plane) (k : Powers) : ℝ := k.prod fun i j => x i^j

noncomputable def pairMatrix {J : Type*} (k : J → Powers)
    (T : Finset (Plane × Plane)) : Matrix T (J × J) ℝ :=
  fun e ij => feature e.val.1 (k ij.1) * feature e.val.2 (k ij.2)

private theorem null_vector {K J : Type*} [Fintype J] (M : Matrix K J ℝ)
    (low : M.rank < Fintype.card J) : ∃ u : J → ℝ, u ≠ 0 ∧ M.mulVec u = 0 := by
  classical
  by_contra! no
  have inj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra nz
    exact no u nz hu
  have eq := LinearMap.finrank_range_of_inj inj
  exact low.ne (by simpa [Matrix.rank] using eq)

private theorem one_form {K J : Type*} [Fintype J] (d : ℕ) (x : K → Plane)
    (k : J → Powers) (inj : Function.Injective k) (deg : ∀ i, (k i).sum (fun _ n => n) ≤ d)
    (low : Matrix.rank (Matrix.of fun e i => feature (x e) (k i)) < Fintype.card J) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧ ∀ e, eval (x e) F = 0 := by
  classical
  let M : Matrix K J ℝ := fun e i => feature (x e) (k i)
  obtain ⟨u,hu,hM⟩ := null_vector M low
  let F : MvPolynomial (Fin 2) ℝ := ∑ i, monomial (k i) (u i)
  refine ⟨F,?_,totalDegree_finsetSum_le (fun i _ => (totalDegree_monomial_le ..).trans (deg i)),?_⟩
  · intro h
    apply hu
    funext i
    have hc := congrArg (coeff (k i)) h
    simpa [F,coeff_sum,coeff_monomial,inj.eq_iff] using hc
  · intro e
    simpa [F,M,feature,Matrix.mulVec,dotProduct,eval_monomial,mul_comm] using congrFun hM e

theorem pinned_forms {J : Type*} [Fintype J] (d : ℕ) (k : J → Powers)
    (inj : Function.Injective k) (deg : ∀ i, (k i).sum (fun _ n => n) ≤ d)
    (z : J) (constant : k z = 0) (T : Finset (Plane × Plane))
    (low : (pairMatrix k T).rank < Fintype.card J) :
    ∃ F G : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ G ≠ 0 ∧ F.totalDegree ≤ d ∧ G.totalDegree ≤ d ∧
      ∀ e ∈ T, eval e.1 F = 0 ∧ eval e.2 G = 0 := by
  classical
  have hL := ((pairMatrix k T).rank_submatrix_le (id : T → T) (fun i => (i,z))).trans_lt low
  have hR := ((pairMatrix k T).rank_submatrix_le (id : T → T) (fun i => (z,i))).trans_lt low
  have left : Matrix.rank (Matrix.of fun (e : T) i => feature e.val.1 (k i)) < Fintype.card J := by
    simpa [Matrix.submatrix,pairMatrix,feature,constant] using hL
  have right : Matrix.rank (Matrix.of fun (e : T) i => feature e.val.2 (k i)) < Fintype.card J := by
    simpa [Matrix.submatrix,pairMatrix,feature,constant] using hR
  obtain ⟨F,hF,fdeg,fa⟩ := one_form d (fun e : T => e.val.1) k inj deg left
  obtain ⟨G,hG,gdeg,gb⟩ := one_form d (fun e : T => e.val.2) k inj deg right
  exact ⟨F,G,hF,hG,fdeg,gdeg,fun e he => ⟨fa ⟨e,he⟩,gb ⟨e,he⟩⟩⟩

theorem rank_to_two_hits {I J : Type*} [Fintype J]
    (A B : Finset Plane) (E : Finset (Plane × Plane)) (C : Finset I)
    (n d : ℕ) (npos : 0 < n) (sides : A.card+B.card ≤ n) (pins : C.card ≤ n)
    (β : ℝ) (bp : 0 < β) (dense : β*(n:ℝ)^2 ≤ E.card) (ends : E ⊆ A ×ˢ B)
    (pin : Plane × Plane → I) (assigned : ∀ e ∈ E, pin e ∈ C)
    (left : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → pin e = pin f → e = f)
    (right : ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → pin e = pin f → e = f)
    (k : J → Powers) (inj : Function.Injective k) (deg : ∀ i, (k i).sum (fun _ n => n) ≤ d)
    (z : J) (constant : k z = 0)
    (low : ∀ i ∈ C, (pairMatrix k (E.filter fun e => pin e = i)).rank < Fintype.card J) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ H.totalDegree ≤ 2*d ∧ β^3/8*(n:ℝ)^2 ≤
      ((E.filter fun e => eval e.1 H = 0 ∧ eval e.2 H = 0).card : ℝ) := by
  classical
  let T (i : I) := E.filter fun e => pin e = i
  have valid (i : I) : ∃ F G : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ G ≠ 0 ∧
      F.totalDegree ≤ d ∧ G.totalDegree ≤ d ∧ ∀ e ∈ T i, eval e.1 F = 0 ∧ eval e.2 G = 0 := by
    by_cases h : i ∈ C
    · exact pinned_forms d k inj deg z constant (T i) (low i h)
    · refine ⟨1,1,one_ne_zero,one_ne_zero,by simp,by simp,?_⟩
      intro e he
      obtain ⟨he,eq⟩ := mem_filter.mp he
      exact (h (eq ▸ assigned e he)).elim
  choose F G hn gn df dg zero using valid
  apply single_zero_set A B E C n d npos sides pins β bp dense ends pin F G
    (fun i _ => ⟨hn i,gn i,df i,dg i⟩) _ left right
  intro e he
  exact ⟨assigned e he,zero (pin e) e (mem_filter.mpr ⟨he,rfl⟩)⟩

end TwoHit
#print axioms TwoHit.rank_to_two_hits
