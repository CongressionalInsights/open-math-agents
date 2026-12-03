import Mathlib

/-! Finite counts and projective-coordinate identities used in the two research arguments. -/
namespace OutputCurvesMiddleTransfers

/-- A proper section through many columns carries many edges if their degrees survived pruning. -/
theorem section_edge_mass {theta n columns minDegree : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ theta)
    (hc : theta*n/4 ≤ columns) (hd : theta*n/4 ≤ minDegree) :
    theta^2*n^2/16 ≤ columns * minDegree := by
  have h : 0 ≤ theta*n/4 := by positivity
  calc
    theta^2*n^2/16 = (theta*n/4)*(theta*n/4) := by ring
    _ ≤ _ := mul_le_mul hc hd h (h.trans hc)

/-- Four distinct affine directions suffice on a binary cubic in an affine direction chart. -/
theorem four_pencil_directions (p : Polynomial ℂ) (slopes : Finset ℂ)
    (hc : 4 ≤ slopes.card) (hd : p.natDegree ≤ 3)
    (vanishes : ∀ m ∈ slopes, p.eval m = 0) : p = 0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p slopes vanishes (by omega)

/-- For a projectivity graph, the observed intersection also gives a point on the inverse line. -/
theorem inverse_chord {P : Type*} (T : P ≃ P) (line : Set P) {b : P}
    (onLine : b ∈ line) (onImage : b ∈ T '' line) : b ∈ line ∧ T.symm b ∈ line := by
  obtain ⟨x,hx,rfl⟩ := onImage
  exact ⟨onLine, by simpa using hx⟩

/-- Successive monomial exponents on (s^M,s^(M+1)) encode both the total degree and
the y-exponent for total degree strictly less than M. -/
theorem exponent_separation {m a b c d : ℕ} (hb : b < m) (hd : d < m)
    (he : m*(a+b)+b = m*(c+d)+d) : a=c ∧ b=d := by
  have hb' := congrArg (fun x : ℕ => x % m) he
  have eqbd : b=d := by simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using hb'
  subst d
  have eqmul : m*(a+b) = m*(c+b) := Nat.add_right_cancel he
  have eqsum := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) eqmul
  exact ⟨by omega, rfl⟩

/-- Changing scales on the two axes preserves the quotient between the two measured directions. -/
theorem transferred_chord {s t d e : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) :
    e/d = (t/s) * (s/d) * (e/t) := by field_simp

/-- The four choices of a mark on each of the two distinct middle rays give a rank-one array. -/
theorem four_chord_directions {s t d e : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) :
    (t/s)*(e/d) = (e/s)*(t/d) := by field_simp

/-- Interchanging the two pivots yields exactly the same homogeneous point at infinity. -/
theorem reverse_site_swap (x y d e X Y : ℝ) :
    ((x+d-x)*Y-(y-(y+e))*X=0 ↔ (x-(x+d))*Y-((y+e)-y)*X=0) ∧
    (x+d)*e + y*d = x*e + (y+e)*d := by
  constructor
  · constructor <;> intro h <;> linear_combination -h
  · ring

/-- An arbitrary set of directions and two arbitrary sets of fractions yield at most k³ values. -/
theorem three_menus (S D H : Finset ℝ) {k : ℕ} (hS : S.card ≤ k)
    (hD : D.card ≤ k) (hH : H.card ≤ k) :
    (((S ×ˢ D) ×ˢ H).image (fun x => x.1.1*x.1.2*x.2)).card ≤ k^3 := by
  classical
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Finset.card_product]
  calc
    S.card * D.card * H.card ≤ k*k*k := Nat.mul_le_mul (Nat.mul_le_mul hS hD) hH
    _ = _ := by ring

/-- A pair of same-role endpoints and an outside root recover their unique partner. -/
theorem partner_fiber {A F : Type*} (roots : Finset A) (partners : Finset F)
    (root : F → A) (reconstruct : A → F) (valid : ∀ f ∈ partners, reconstruct (root f)=f)
    (allowed : ∀ f ∈ partners, root f ∈ roots) : partners.card ≤ roots.card := by
  apply Finset.card_le_card_of_injOn root allowed
  intro f hf g hg hfg
  calc
    f = reconstruct (root f) := (valid f hf).symm
    _ = reconstruct (root g) := congrArg reconstruct hfg
    _ = g := valid g hg

/-- Thin the same columns for every partner when each surviving reading has small fibers. -/
theorem simultaneous_distinct_columns {P V W : Type*} [DecidableEq W]
    (partners : Finset P) (columns : Finset V) (read : P → V → W) (r m : ℕ)
    (fibers : ∀ p ∈ partners, ∀ v ∈ columns,
      (columns.filter (fun w => read p w = read p v)).card ≤ r)
    (room : m*(partners.card*r+1) ≤ columns.card) :
    ∃ chosen ⊆ columns, chosen.card = m ∧
      ∀ p ∈ partners, Set.InjOn (read p) (chosen : Set V) := by
  classical
  let block (v : V) := insert v (partners.biUnion fun p =>
    columns.filter (fun w => read p w = read p v))
  have cost (v : V) (hv : v ∈ columns) : (block v).card ≤ partners.card*r+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul _ _ r (fun p hp => fibers p hp v hv)) 1)
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨C,hC,hcard,hinj⟩ := ih (by omega)
    have covered := Finset.card_biUnion_le_card_mul C block (partners.card*r+1)
      (fun v hv => cost v (hC hv))
    rw [hcard] at covered
    obtain ⟨v,hv,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (C.biUnion block).card < columns.card by omega)
    have outside : v ∉ C := by
      intro h
      exact hfree (Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_insert_self _ _⟩)
    refine ⟨insert v C, Finset.insert_subset hv hC, by simp [outside,hcard], ?_⟩
    intro p hp
    rw [Finset.coe_insert, Set.injOn_insert outside]
    refine ⟨hinj p hp, ?_⟩
    rintro ⟨w,hw,heq⟩
    apply hfree
    exact Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hv,heq.symm⟩⟩)⟩

end OutputCurvesMiddleTransfers
