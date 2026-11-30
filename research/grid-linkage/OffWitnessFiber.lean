import TriangleAnchorGain

namespace OffWitnessFiber

variable {K : Type*} [Field K]

/-- An affine witness realizing the given vertex equation for every z. -/
def witness (x z a : K) := (z-a*x)/(1-a)

theorem recover_vertex (x z a : K) (ha : 1-a ≠ 0) :
    a*x + (1-a)*witness x z a = z := by
  unfold witness
  field_simp
  ring

theorem solve_gain (a b d g : Kˣ) : a*d/b = g ↔ b = a*d/g := by
  constructor
  · intro h
    rw [← h]
    apply Units.ext
    push_cast
    field_simp
  · rintro rfl
    apply Units.ext
    push_cast
    field_simp

/-- In particular a fixed product puts no equation on either coordinate of z
if both side witnesses may follow z. Apply the scalar formula coordinatewise. -/
theorem every_vertex (x y z : Fin 2 → K) (a b d g : Kˣ)
    (ha : 1-(a:K) ≠ 0) (hb : 1-(b:K) ≠ 0) (hb' : b = a*d/g) :
    ∃ U V : Fin 2 → K, (∀ i, z i = (a:K)*x i + (1-(a:K))*U i) ∧
      (∀ i, z i = (b:K)*y i + (1-(b:K))*V i) ∧ a*d/b = g :=
  ⟨fun i => witness (x i) (z i) a, fun i => witness (y i) (z i) b,
   fun i => (recover_vertex (x i) (z i) a ha).symm,
   fun i => (recover_vertex (y i) (z i) b hb).symm, (solve_gain _ _ _ _).2 hb'⟩

/-- Holding an apex fixed in four triangles cancels every radial coefficient. -/
theorem rectangle (a₁ a₂ b₁ b₂ d₁₁ d₁₂ d₂₁ d₂₂ : Kˣ) :
    ((a₁*d₁₁/b₁)*(a₂*d₂₂/b₂))/((a₁*d₁₂/b₂)*(a₂*d₂₁/b₁)) =
      (d₁₁*d₂₂)/(d₁₂*d₂₁) := by
  apply Units.ext
  push_cast
  field_simp

/-- Two apexes eliminate the shared vertex X, leaving a point on the apex line. -/
theorem two_apex_connector (a b : K) (x z z' : Fin 3 → K) (i : Fin 3) :
    b*(z i-a*x i) - a*(z' i-b*x i) = b*z i-a*z' i := by ring

end OffWitnessFiber
