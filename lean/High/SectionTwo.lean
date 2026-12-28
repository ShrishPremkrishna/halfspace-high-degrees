import High.RigidFinal
import High.ElevenForm
import High.Transverse

/-! What is left of the theorem for high degrees: Eq4 for one cutoff. -/
namespace Halfspace.Noise

theorem high_of_eq4 (q : EndCut) (smooth : Eq4 q) : Cutoff.High :=
  high_of_section_two q smooth (eleven q) (mixed q) (transverse q)

#print axioms high_of_eq4
end Halfspace.Noise
