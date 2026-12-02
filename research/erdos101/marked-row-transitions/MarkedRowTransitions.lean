import Mathlib

/-! Actual row transitions on a cuspidal or a smooth real cubic, and finite
support for lifting cyclic scores on selected physical triples. -/

namespace MarkedRowTransitions

open Polynomial Finset
open scoped BigOperators Classical

/-- Counting common columns of four physical rows uses two applications of
Cauchy–Schwarz before removing tuples of rows with any repeated entry. -/
theorem four_row_moment {J : Type*} (columns : Finset J) (degree : J → ℕ) :
    (∑ j ∈ columns, degree j)^4 ≤ columns.card^3 * ∑ j ∈ columns, (degree j)^4 := by
  have cs (d : J → ℕ) : (∑ j ∈ columns, d j)^2 ≤ columns.card * ∑ j ∈ columns, (d j)^2 := by
    simpa using columns.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℕ)) d
  have second := cs (fun j => (degree j)^2)
  simp only [← pow_mul] at second
  calc
    _ = ((∑ j ∈ columns, degree j)^2)^2 := by ring
    _ ≤ (columns.card*(∑ j ∈ columns, (degree j)^2))^2 := Nat.pow_le_pow_left (cs degree) 2
    _ = columns.card^2 * (∑ j ∈ columns, (degree j)^2)^2 := by ring
    _ ≤ columns.card^2 * (columns.card * ∑ j ∈ columns, (degree j)^4) := Nat.mul_le_mul_left _ second
    _ = _ := by ring

/-- An edge of the row map is witnessed by two records in the same actual column. -/
def physicalMove {α : Type*} (lines : Finset (α × α × α)) (r a z x : α) : Prop :=
  ∃ b, (r,b,z) ∈ lines ∧ (a,b,x) ∈ lines

/-- The row and column successors agree at the same physical output on each chosen record. -/
def hasSuccessors {α : Type*} (bases lines : Finset (α × α × α))
    (rowStep colStep outStep : α → α) : Prop :=
  ∀ ⦃i j x⦄, (i,j,x) ∈ bases → (i,j,x) ∈ lines ∧
    (rowStep i,j,outStep x) ∈ lines ∧ (i,colStep j,outStep x) ∈ lines

/-- Records reached from a fixed root through a shared column for which all four
steps around the square occur on the two specified row maps. -/
noncomputable def witnessedRecords {α : Type*} (lines : Finset (α × α × α))
    (rowStep outStep : α → α) (r : α) : Finset (α × α × α) :=
  lines.filter fun e => ∃ z, (r,e.2.1,z) ∈ lines ∧
    physicalMove lines r (rowStep r) z (outStep z) ∧
    physicalMove lines r e.1 z e.2.2 ∧
    physicalMove lines r (rowStep r) e.2.2 (outStep e.2.2) ∧
    physicalMove lines r e.1 (outStep z) (outStep e.2.2)

theorem rooted_diamond {α : Type*} {bases lines : Finset (α × α × α)}
    {rowStep colStep outStep : α → α} (good : hasSuccessors bases lines rowStep colStep outStep)
    {r a b c z x : α} (root : (r,b,z) ∈ bases) (partner : (a,b,x) ∈ bases)
    (otherColumn : (r,c,x) ∈ bases) : (a,b,x) ∈ witnessedRecords lines rowStep outStep r := by
  obtain ⟨hz, hzr, hzc⟩ := good root
  obtain ⟨hx, _, hxc⟩ := good partner
  obtain ⟨hc, hcr, _⟩ := good otherColumn
  exact mem_filter.mpr ⟨hx, z, hz, ⟨b, hz, hzr⟩, ⟨b, hz, hx⟩,
    ⟨c, hc, hcr⟩, ⟨colStep b, hzc, hxc⟩⟩

open SimpleGraph TripartiteFromTriangles in
/-- Dense simultaneous successors produce quadratically many genuine square
records at one root. The triangle-removal count follows the anchor argument
in Erdos101.Ceva.anchor_last in the registered R2.H2 proof. -/
theorem dense_rooted_diamonds {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (bases lines : Finset (α × α × α)) [ExplicitDisjoint lines]
    (rowStep colStep outStep : α → α) (good : hasSuccessors bases lines rowStep colStep outStep)
    {δ : ℝ} (hδ : 0 < δ) (density : δ * (Fintype.card α : ℝ)^2 ≤ bases.card) :
    ∃ r, triangleRemovalBound (δ/9) * (Fintype.card α : ℝ)^2 ≤
      (witnessedRecords lines rowStep outStep r).card := by
  classical
  have : ExplicitDisjoint bases :=
    ⟨fun {_ _ _ _} h k => ExplicitDisjoint.inj₀ (good h).1 (good k).1,
     fun {_ _ _ _} h k => ExplicitDisjoint.inj₁ (good h).1 (good k).1,
     fun {_ _ _ _} h k => ExplicitDisjoint.inj₂ (good h).1 (good k).1⟩
  have far : (graph bases).FarFromTriangleFree (δ/9) := by
    apply farFromTriangleFree
    push_cast
    calc
      _ = δ * (Fintype.card α : ℝ)^2 := by ring
      _ ≤ _ := density
  let records := witnessedRecords lines rowStep outStep
  let images (r : α) := (records r).image (fun e => toTriangle (r,e.2.1,e.2.2))
  let cliques := (graph bases).cliqueFinset 3
  have cover : cliques ⊆ univ.biUnion images := by
    intro s hs
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨r,b,x,he,rb,rx,bx⟩ := graph_triple hij hik hjk
    obtain ⟨z,hz⟩ := Graph.in₀₁_iff.mp rb
    obtain ⟨c,hc⟩ := Graph.in₀₂_iff.mp rx
    obtain ⟨a,ha⟩ := Graph.in₁₂_iff.mp bx
    exact mem_biUnion.mpr ⟨r, mem_univ _, mem_image.mpr
      ⟨(a,b,x), rooted_diamond good hz ha hc, he⟩⟩
  obtain ⟨r,_,peak⟩ := (univ : Finset α).exists_max_image (fun p => (records p).card) univ_nonempty
  have upper : cliques.card ≤ Fintype.card α * (records r).card := calc
    _ ≤ _ := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _ : α, (records r).card := sum_le_sum fun p hp => card_image_le.trans (peak p hp)
    _ = _ := by simp
  have lower : triangleRemovalBound (δ/9) * (Fintype.card α : ℝ)^3 ≤ cliques.card := by
    apply le_trans _ far.le_card_cliqueFinset
    apply mul_le_mul_of_nonneg_left _ (triangleRemovalBound_pos (div_pos hδ (by norm_num))).le
    gcongr
    simp only [Fintype.card_sum]
    omega
  have npos : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨r, le_of_mul_le_mul_right ?_ npos⟩
  calc
    _ = triangleRemovalBound (δ/9) * (Fintype.card α : ℝ)^3 := by ring
    _ ≤ cliques.card := lower
    _ ≤ _ := by rw [mul_comm]; exact_mod_cast upper

open SimpleGraph.TripartiteFromTriangles in
/-- Each partner has at most one record per column. After omitting the root
and its successor, many records therefore require many partners with many starts. -/
theorem partner_count {α : Type*} [Fintype α] [DecidableEq α]
    (records lines : Finset (α × α × α)) [ExplicitDisjoint lines] (included : records ⊆ lines)
    (r s : α) (k : ℕ) :
    let count (a : α) := (records.filter fun e => e.1 = a).card
    let partners := (univ : Finset α).filter fun a => a ≠ r ∧ a ≠ s ∧ k ≤ count a
    records.card ≤ (k + 2 + partners.card) * Fintype.card α := by
  classical
  intro count partners
  let n := Fintype.card α
  have cap (a : α) : count a ≤ n := by
    change _ ≤ (univ : Finset α).card
    apply card_le_card_of_injOn (fun e => e.2.1) (fun _ _ => mem_univ _)
    rintro ⟨i,b,x⟩ hi ⟨i',b',y⟩ hj eq
    have ih : (i,b,x) ∈ lines := included (mem_filter.mp hi).1
    have jh : (i',b',y) ∈ lines := included (mem_filter.mp hj).1
    have rowEq : i' = i := (show i'=a from (mem_filter.mp hj).2).trans
      (show i=a from (mem_filter.mp hi).2).symm
    change b = b' at eq
    subst i'
    subst b'
    rw [ExplicitDisjoint.inj₂ ih jh]
  have budget (a : α) : count a ≤
      k + (if a=r then n else 0) + (if a=s then n else 0) + (if a ∈ partners then n else 0) := by
    have top := cap a
    by_cases hr : a = r
    · rw [if_pos hr]
      omega
    by_cases hs : a = s
    · rw [if_pos hs]
      omega
    by_cases hk : k ≤ count a
    · have hp : a ∈ partners := mem_filter.mpr ⟨mem_univ _, hr, hs, hk⟩
      rw [if_pos hp]
      omega
    omega
  have sumPartners : (∑ a : α, if a ∈ partners then n else 0) = partners.card*n := by
    rw [← sum_filter]
    simp
  calc
    _ = ∑ a, count a := by
      simpa [count] using (sum_card_fiberwise_eq_card_filter records univ Prod.fst).symm
    _ ≤ _ := sum_le_sum fun a _ => budget a
    _ = _ := by simp [sum_add_distrib, sumPartners, n]; ring

/-- Every arm of a tested rectangle is an actual cell. -/
noncomputable def rectangleHits {I J A : Type*} [DecidableEq I] [DecidableEq J] [AddCommGroup A]
    (cells : Finset (I × J)) (out : I → J → A) (base : I × J) : Finset (I × J) :=
  cells.filter fun e => e.1 ≠ base.1 ∧ e.2 ≠ base.2 ∧ (e.1,base.2) ∈ cells ∧
    (base.1,e.2) ∈ cells ∧ out e.1 e.2-out e.1 base.2=out base.1 e.2-out base.1 base.2

/-- A common base supplies row and column potentials for all its witnessed
rectangles. This works with values in any abelian group, including the circle. -/
theorem rectangle_potentials {I J A : Type*} [DecidableEq I] [DecidableEq J] [AddCommGroup A]
    (cells : Finset (I × J)) (out : I → J → A) (hne : cells.Nonempty) :
    ∃ u : I → A, ∃ v : J → A, (∑ b ∈ cells, (rectangleHits cells out b).card) ≤
      cells.card*(cells.filter (fun e => u e.1+v e.2=out e.1 e.2)).card := by
  classical
  obtain ⟨b,_,peak⟩ := cells.exists_max_image (fun b => (rectangleHits cells out b).card) hne
  let u := fun i => out i b.2-out b.1 b.2
  let v := fun j => out b.1 j
  refine ⟨u,v,?_⟩
  have sub : rectangleHits cells out b ⊆ cells.filter (fun e => u e.1+v e.2=out e.1 e.2) := by
    intro e he
    obtain ⟨hc,_,_,_,_,eq⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hc,?_⟩
    dsimp [u,v]
    calc
      _ = (out b.1 e.2-out b.1 b.2)+out e.1 b.2 := by abel
      _ = (out e.1 e.2-out e.1 b.2)+out e.1 b.2 := by rw [eq]
      _ = _ := sub_add_cancel _ _
  calc
    _ ≤ ∑ _e ∈ cells, (rectangleHits cells out b).card := sum_le_sum peak
    _ = cells.card*(rectangleHits cells out b).card := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)

/-- The translated rational function is compared in an eigenbasis of the
proposed hyperbolic transformation. Clearing denominators retains poles. -/
noncomputable def cuspTest (num den : ℝ[X]) (shift scale : ℝ) : ℝ[X] :=
  num.taylor shift * den - C scale * num * den.taylor shift

theorem cusp_nonzero {num den : ℝ[X]} (hn : num ≠ 0) (hd : den ≠ 0)
    (shift : ℝ) {scale : ℝ} (hs : scale ≠ 1) : cuspTest num den shift scale ≠ 0 := by
  intro hz
  have eq := sub_eq_zero.mp hz
  have lead := congrArg Polynomial.leadingCoeff eq
  simp only [leadingCoeff_mul, leadingCoeff_taylor, leadingCoeff_C] at lead
  have prod := mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (leadingCoeff_ne_zero.mpr hd)
  apply hs
  apply mul_right_cancel₀ prod
  simpa only [one_mul, mul_assoc] using lead.symm

theorem cusp_hits (starts : Finset ℝ) {num den : ℝ[X]} (hn : num ≠ 0) (hd : den ≠ 0)
    (shift : ℝ) {scale : ℝ} (hs : scale ≠ 1)
    (hit : ∀ x ∈ starts, num.eval (x+shift)*den.eval x =
      scale*num.eval x*den.eval (x+shift)) :
    starts.card ≤ num.natDegree + den.natDegree := by
  let q := cuspTest num den shift scale
  have roots : starts.val ⊆ q.roots := by
    intro x hx
    apply (mem_roots (cusp_nonzero hn hd shift hs)).2
    simpa [q, cuspTest, taylor_eval] using sub_eq_zero.mpr (hit x hx)
  apply (card_le_degree_of_subset_roots roots).trans
  apply (natDegree_sub_le ..).trans
  exact max_le (by simpa using (show (num.taylor shift * den).natDegree ≤
      (num.taylor shift).natDegree + den.natDegree from natDegree_mul_le))
    ((natDegree_mul_le ..).trans (by simpa using Nat.add_le_add_right (natDegree_C_mul_le scale num) den.natDegree))

/-- For a Weierstrass curve use t=x-u and s=x'-u, where (u,v) is
the translating point. The chord has slope m and y=v+m*t. -/
theorem chord_relation {t s m b c v : ℝ} (ht : t ≠ 0)
    (curve : (v+m*t)^2 = v^2+b*t+c*t^2+t^3) (target : s=m^2-c-t) :
    (b-s*t)^2=4*v^2*(s+c+t) := by
  have zero : t*(2*v*m-(b-s*t))=0 := by rw [target]; linear_combination curve
  have eq := (mul_eq_zero.mp zero).resolve_left ht
  rw [← sub_eq_zero.mp eq, target]
  ring

noncomputable def curvePoly (v b c : ℝ) : ℝ[X] := X^3 + (C c*X^2 + C b*X + C (v^2))

noncomputable def chordTest (v b c : ℝ) (num den : ℝ[X]) : ℝ[X] :=
  (C b*den-X*num)^2 - C (4*v^2)*(num*den+(C c+X)*den^2)

theorem curve_degree (v b c : ℝ) : (curvePoly v b c).natDegree=3 := by
  unfold curvePoly
  compute_degree!

theorem chord_identity (v b c : ℝ) (num den : ℝ[X]) :
    (C (2*v^2)*den + X*(C b*den-X*num))^2 - curvePoly v b c*(C (2*v)*den)^2 =
      X^2*chordTest v b c num den := by
  unfold curvePoly chordTest
  simp only [map_mul, map_pow, map_ofNat]
  ring

/-- A nonzero rational denominator cannot turn the shifted monic cubic
into a square, since the degrees of the two sides have different parity. -/
theorem chord_nonzero {v : ℝ} (hv : v ≠ 0) (b c : ℝ) (num : ℝ[X]) {den : ℝ[X]}
    (hd : den ≠ 0) : chordTest v b c num den ≠ 0 := by
  intro hz
  have ident := chord_identity v b c num den
  rw [hz, mul_zero, sub_eq_zero] at ident
  have cf : curvePoly v b c ≠ 0 := by
    intro h
    simpa [h] using curve_degree v b c
  have dv : C (2*v)*den ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by positivity)) hd
  have deg := congrArg Polynomial.natDegree ident
  rw [natDegree_mul cf (pow_ne_zero 2 dv), curve_degree, natDegree_pow, natDegree_pow] at deg
  omega

theorem chord_degree (v b c : ℝ) (num den : ℝ[X])
    (hn : num.natDegree ≤ 1) (hd : den.natDegree ≤ 1) :
    (chordTest v b c num den).natDegree ≤ 4 := by
  have nlin : (X*num).natDegree ≤ 2 := natDegree_mul_le.trans (by simp only [natDegree_X]; omega)
  have dlin := (natDegree_C_mul_le b den).trans hd
  have diff : (C b*den-X*num).natDegree ≤ 2 := (natDegree_sub_le ..).trans (max_le (by omega) nlin)
  have prod : (num*den).natDegree ≤ 2 := (natDegree_mul_le ..).trans (by omega)
  have lc : (C c+X).natDegree ≤ 1 := (natDegree_add_le ..).trans (by simp)
  have ds : (den^2).natDegree ≤ 2 := by simpa using natDegree_pow_le_of_le 2 hd
  have cubic : ((C c+X)*den^2).natDegree ≤ 3 := (natDegree_mul_le ..).trans (by omega)
  apply (natDegree_sub_le ..).trans
  exact max_le (by simpa using natDegree_pow_le_of_le 2 diff)
    ((natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le (by omega) (by omega))))

theorem chord_hits (starts : Finset ℝ) {v : ℝ} (hv : v ≠ 0) (b c : ℝ)
    (num den : ℝ[X]) (nz : den ≠ 0) (hn : num.natDegree ≤ 1) (hd : den.natDegree ≤ 1)
    (marked : ∀ t ∈ starts, ∃ s m : ℝ, t ≠ 0 ∧ (v+m*t)^2=v^2+b*t+c*t^2+t^3 ∧
       s=m^2-c-t ∧ num.eval t=s*den.eval t) : starts.card ≤ 4 := by
  have roots : starts.val ⊆ (chordTest v b c num den).roots := by
    intro t ht
    obtain ⟨s,m,ne,onCurve,target,score⟩ := marked t ht
    have eq := chord_relation ne onCurve target
    apply (mem_roots (chord_nonzero hv b c num nz)).2
    simp only [IsRoot, chordTest, eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X, score]
    linear_combination (den.eval t)^2 * eq
  exact (card_le_degree_of_subset_roots roots).trans (chord_degree v b c num den hn hd)

theorem commutator_factor (a b c d k x : ℝ) :
    k*(a*x+b)*(c*(k*x)+d)-(a*(k*x)+b)*(c*x+d) =
      (k-1)*(a*c*k*x^2+b*c*(k+1)*x+b*d) := by ring

theorem quadratic_three {a b c x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have pair (u v : ℝ) (ne : u ≠ v) (hu : a*u^2+b*u+c=0) (hv : a*v^2+b*v+c=0) :
      a*(u+v)+b=0 := by
    apply (mul_eq_zero.mp (show (u-v)*(a*(u+v)+b)=0 by linear_combination hu-hv)).resolve_left
    exact sub_ne_zero.mpr ne
  have xy := pair x y hxy hx hy
  have xz := pair x z hxz hx hz
  have zero : a*(y-z)=0 := by linear_combination xy-xz
  have ha := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr hyz)
  simp_all

/-- Three finite projective starts with equal composed endpoints force a
projectivity commuting with a positive, nonidentity dilation to be diagonal. -/
theorem diagonal_of_three {a b c d k x y z : ℝ} (hk : 0 < k) (hne : k ≠ 1)
    (det : a*d-b*c ≠ 0) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (agree : ∀ u ∈ ({x,y,z} : Finset ℝ), k*(a*u+b)*(c*(k*u)+d)=(a*(k*u)+b)*(c*u+d)) :
    b=0 ∧ c=0 := by
  have root (u) (hu : u ∈ ({x,y,z} : Finset ℝ)) : a*c*k*u^2+b*c*(k+1)*u+b*d=0 := by
    have q := commutator_factor a b c d k u
    rw [agree u hu, sub_self] at q
    exact (mul_eq_zero.mp q.symm).resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨ac,bc,bd⟩ := quadratic_three hxy hyz hxz (root x (by simp)) (root y (by simp)) (root z (by simp))
  have nbc := (mul_eq_zero.mp bc).resolve_right (by positivity)
  have nad : a*d ≠ 0 := by simpa [nbc] using det
  exact ⟨(mul_eq_zero.mp bd).resolve_right (right_ne_zero_of_mul nad),
    (mul_eq_zero.mp ((mul_eq_zero.mp ac).resolve_right hk.ne')).resolve_left (left_ne_zero_of_mul nad)⟩

/-- A proper nonempty subset of a single finite cycle cannot be invariant.
Thus three matched starts are insufficient if a fourth distinct edge is needed
to witness the two composed paths. -/
theorem growing_starts {α : Type*} [DecidableEq α] (shift : α → α)
    (singleOrbit : ∀ a b, ∃ n : ℕ, shift^[n] a=b)
    (starts good : Finset α) (sub : starts ⊆ good)
    (next : ∀ a ∈ starts, shift a ∈ good) (seed : starts.Nonempty)
    (outside : ∃ b, b ∉ starts) : starts.card < good.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
  rintro rfl
  obtain ⟨a,ha⟩ := seed
  obtain ⟨b,hb⟩ := outside
  obtain ⟨n,hn⟩ := singleOrbit a b
  have stays (i : ℕ) : shift^[i] a ∈ starts := by
    induction i with
    | zero => exact ha
    | succ i ih => simpa only [Function.iterate_succ_apply'] using next _ ih
  exact hb (hn ▸ stays n)

/-- A finite invariant ramification set cannot contain more distinct iterates
of one point than its own cardinality. -/
theorem orbit_budget {α : Type*} [DecidableEq α] (ram : Finset α) (x : α)
    (shift : α → α) (closed : ∀ a ∈ ram, shift a ∈ ram) (hx : x ∈ ram)
    (p : ℕ) (distinct : Function.Injective (fun i : Fin p => shift^[(i : ℕ)] x)) :
    p ≤ ram.card := by
  have stays (i : ℕ) : shift^[i] x ∈ ram := by
    induction i with
    | zero => exact hx
    | succ i ih => simpa only [Function.iterate_succ_apply'] using closed _ ih
  have h := card_le_card_of_injOn (s := (univ : Finset (Fin p))) (t := ram)
    (fun i : Fin p => shift^[(i : ℕ)] x) (fun i _ => stays i) (fun _ _ _ _ h => distinct h)
  simpa using h

theorem finite_table_constant {A : Type*} [AddCommGroup A] [Fintype A] (u v w : A → ℝ)
    (rule : ∀ i j, u i + v j = w (i+j)) (x : A) : w x=w 0 := by
  have row (i : A) : u i + v 0 = w i := by simpa using rule i 0
  have col (i : A) : u 0 + v i = w i := by simpa using rule 0 i
  let f : A →+ ℝ := {
    toFun := fun i => w i-w 0
    map_zero' := sub_self _
    map_add' := fun i j => by
      linarith [rule i j, row i, col j, row 0] }
  have h := f.map_nsmul (Fintype.card A) x
  rw [card_nsmul_eq_zero, map_zero, nsmul_eq_mul] at h
  have pos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left pos.ne')

theorem center_lift {u v w : ℝ} {m : ℤ} (lo : -(1:ℝ)/2 ≤ u+v) (hi : u+v < 1/2)
    (wl : -(1:ℝ)/2 ≤ w) (wh : w < 1/2) (same : u+v=w+m) : u+v=w := by
  have left : (-1 : ℝ) < (m : ℝ) := by linarith
  have right : (m : ℝ) < 1 := by linarith
  have left' : (-1 : ℤ) < m := by exact_mod_cast left
  have right' : m < (1 : ℤ) := by exact_mod_cast right
  have h : m=0 := by omega
  simpa [h] using same

def InUnit (x : ℝ) : Prop := -(1:ℝ)/2 ≤ x ∧ x < 1/2

noncomputable def centered (x : ℝ) : ℝ := x - ↑⌊x+1/2⌋

noncomputable def halfShift (b : Bool) : ℝ := if b then 1/2 else 0

theorem centered_bounds (x : ℝ) : InUnit (centered x) := by
  unfold centered InUnit
  constructor <;> linarith [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]

theorem centered_fixed {x : ℝ} (h : InUnit x) : centered x=x := by
  obtain ⟨hl,hu⟩ := h
  have eq : ⌊x+1/2⌋=0 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  unfold centered
  rw [eq, Int.cast_zero, sub_zero]

theorem centered_integer (x : ℝ) (m : ℤ) : centered (x+m)=centered x := by
  unfold centered
  rw [show x+(m:ℝ)+1/2=x+1/2+m by ring, Int.floor_add_intCast, Int.cast_add]
  ring

theorem half_pair (x : ℝ) : ∃ a : ℝ, ∃ perm : Equiv.Perm Bool,
    -(1:ℝ)/2 ≤ a ∧ a < 0 ∧ ∀ q, centered (x+halfShift q)=a+halfShift (perm q) := by
  have ⟨hl,hu⟩ := centered_bounds x
  have move (s : ℝ) : centered (x+s) = centered (centered x+s) := by
    calc
      _ = centered ((centered x+s)+(⌊x+1/2⌋:ℤ)) := by unfold centered; congr 1 <;> ring_nf
      _ = _ := centered_integer _ _
  by_cases neg : centered x < 0
  · refine ⟨centered x,Equiv.refl _,hl,neg,?_⟩
    intro q
    cases q with
    | false => simp [halfShift]
    | true =>
      simp only [halfShift, if_true, Equiv.refl_apply]
      rw [move, centered_fixed]
      exact ⟨by linarith, by linarith⟩
  · refine ⟨centered x-1/2,Equiv.boolNot,by linarith,by linarith,?_⟩
    intro q
    cases q with
    | false => simp [halfShift]
    | true =>
      change centered (x+1/2)=centered x-1/2+0
      rw [add_zero,move,show centered x+1/2=(centered x-1/2)+(1:ℤ) by norm_num; ring,
        centered_integer,centered_fixed]
      exact ⟨by linarith, by linarith⟩

theorem three_offsets {a b : ℝ} (al : -(1:ℝ)/2 ≤ a) (au : a < 0)
    (bl : -(1:ℝ)/2 ≤ b) (bu : b < 0) :
    ((univ : Finset (Bool × Bool)).filter (fun q =>
      InUnit (a+halfShift q.1+(b+halfShift q.2)))).card=3 := by
  classical
  let bad : Bool × Bool := if -(1:ℝ)/2 ≤ a+b then (true,true) else (false,false)
  have excl : (univ.filter fun q : Bool × Bool =>
      InUnit (a+halfShift q.1+(b+halfShift q.2))) = univ.erase bad := by
    ext ⟨s,t⟩
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    by_cases h : -(1:ℝ)/2 ≤ a+b <;> cases s <;> cases t <;>
      simp [bad, h, halfShift, InUnit] <;> (try constructor) <;> (try intro _) <;> linarith
  rw [excl, card_erase_of_mem (mem_univ bad)]
  decide

theorem three_circle_choices {u v w : ℝ} (m : ℤ) (rule : u+v=w+m) :
    ((univ : Finset (Bool × Bool)).filter (fun q =>
      centered (u+halfShift q.1)+centered (v+halfShift q.2) =
        centered (w+halfShift q.1+halfShift q.2))).card=3 := by
  classical
  obtain ⟨a,p,al,au,first⟩ := half_pair u
  obtain ⟨b,r,bl,bu,second⟩ := half_pair v
  rw [← three_offsets al au bl bu]
  apply card_equiv (p.prodCongr r)
  intro ⟨s,t⟩
  simp only [mem_filter,mem_univ,true_and,Equiv.prodCongr_apply]
  change _ ↔ InUnit (a+halfShift (p s)+(b+halfShift (r t)))
  rw [← first,← second]
  constructor
  · intro h
    rw [h]
    exact centered_bounds _
  · rintro ⟨lo,hi⟩
    obtain ⟨wl,wh⟩ := centered_bounds (w+halfShift s+halfShift t)
    apply center_lift (m := m-⌊u+halfShift s+1/2⌋-⌊v+halfShift t+1/2⌋+
      ⌊w+halfShift s+halfShift t+1/2⌋) lo hi wl wh
    unfold centered
    push_cast
    linarith

/-- One pair of half-turns works for a common set of at least three quarters
of all records. The input and output scores may repeat across different lines. -/
theorem dense_circle_lift {I : Type*} (records : Finset I) (u v w : I → ℝ)
    (rule : ∀ i ∈ records, ∃ m : ℤ, u i+v i=w i+m) : ∃ q : Bool × Bool,
      3*records.card ≤ 4*(records.filter (fun i =>
        centered (u i+halfShift q.1)+centered (v i+halfShift q.2) =
          centered (w i+halfShift q.1+halfShift q.2))).card := by
  classical
  let good := fun (i : I) (q : Bool × Bool) =>
    centered (u i+halfShift q.1)+centered (v i+halfShift q.2) =
      centered (w i+halfShift q.1+halfShift q.2)
  have each (i) (hi : i ∈ records) : (univ.filter (good i)).card=3 := by
    obtain ⟨m,hm⟩ := rule i hi
    exact three_circle_choices m hm
  let kept := fun q => (records.filter (fun i => good i q)).card
  have total : (∑ q : Bool × Bool, kept q)=records.card*3 := by
    have swap : (∑ i ∈ records,(univ.filter (good i)).card)=∑ q : Bool × Bool, kept q :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
    rw [← swap, sum_congr rfl each]
    simp
  obtain ⟨q,_,maximal⟩ := univ.exists_max_image kept univ_nonempty
  refine ⟨q,?_⟩
  change 3*records.card ≤ 4*kept q
  have upper := sum_le_sum maximal
  simpa [total, Nat.mul_comm] using upper

/-- A small second moment of physical output fibers controls how many
marks can lie in large fibers before lifting circle coordinates. -/
theorem heavy_output_marks {I : Type*} (fibers : Finset I) (size : I → ℕ) (cut : ℕ) :
    cut*(∑ i ∈ fibers.filter (fun i => cut ≤ size i), size i) ≤ ∑ i ∈ fibers, (size i)^2 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ fibers.filter (fun i => cut ≤ size i), (size i)^2 := by
      apply sum_le_sum
      intro i hi
      simpa [sq] using Nat.mul_le_mul_right (size i) (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem seven_carry : ((univ : Finset (Fin 7 × Fin 7)).filter (fun p =>
    let center := fun x : ℕ => (((x+3)%7 : ℕ) : ℤ)-3
    center p.1.val + center p.2.val = center (p.1.val+p.2.val))).card=37 := by decide

open scoped Matrix

abbrev IntPoint := ℤ × ℤ × ℤ

/-- Integer homogeneous coordinates of the three rational cosets, in cyclic
index order. The affine chart has strictly positive last coordinate. -/
def fixture (role : Fin 3) : Fin 7 → IntPoint := ![
  ![(-560,10192,1),(-26880,-351232,125),(-26880,175616,27),(-168,392,1),
    (-896,-9856,1),(-256,4096,1),(-448,-8512,1)],
  ![(64064,-6958784,2197),(1281280,62820352,1331),(49280,-2283904,125),(120,6808,1),
    (102144,-7271936,27),(-102144,5067776,6859),(27664,4703216,1)],
  ![(-385072128,3597997312,2048383),(-108492544,-165566464,103823),
    (-63536480,-435458912,357911),(-471792160,6895563808,614125),
    (-13343079680,-240069179392,42508549),(-5651186688,105601500928,15813251),
    (-4016502,-65365363,5832)]] role

def onFixture (p : IntPoint) : Prop :=
  p.2.1^2*p.2.2=p.1^3+1233*p.1^2*p.2.2+197120*p.1*p.2.2^2+3211264*p.2.2^3

def area (p q r : IntPoint) : ℤ :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1) + p.2.1*(q.2.2*r.1-q.1*r.2.2) +
    p.2.2*(q.1*r.2.1-q.2.1*r.1)

def xBracket (p q : IntPoint) : ℤ := p.1*q.2.2-q.1*p.2.2

theorem fixture_points : (∀ r i, 0 < (fixture r i).2.2 ∧ onFixture (fixture r i)) ∧
    (∀ u v : Fin 3 × Fin 7, u ≠ v → xBracket (fixture u.1 u.2) (fixture v.1 v.2) ≠ 0) := by
  unfold onFixture
  decide

theorem fixture_lines : ∀ i j k : Fin 7,
    area (fixture 0 i) (fixture 1 j) (fixture 2 k)=0 ↔ i+j=k := by decide

/-- Cross-ratios are compared projectively using integer brackets, so the
test does not divide by an approximate determinant. -/
def fixtureRatio (i j k l : Fin 7) : ℤ × ℤ :=
  let b := fun u v => xBracket (fixture 2 u) (fixture 2 v)
  (b i k*b j l,b i l*b j k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fixture_no_four : ∀ h : Fin 6, ∀ i j k l : Fin 7, i < j → j < k → k < l →
    let s := h.succ
    let u := fixtureRatio i j k l
    let v := fixtureRatio (i+s) (j+s) (k+s) (l+s)
    u.1*v.2 ≠ v.1*u.2 := by decide

theorem projective_bracket (a b c d x z y w : ℝ) :
    (a*x+b*z)*(c*y+d*w)-(c*x+d*z)*(a*y+b*w)=(a*d-b*c)*(x*w-z*y) := by ring

end MarkedRowTransitions
