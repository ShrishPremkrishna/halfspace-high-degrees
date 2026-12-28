import High.SectionTwo
import High.FixGoal
import High.EqMain
import High.EqTarget

/-! The theorem for high degrees and the whole target: all parts joined. -/
namespace Halfspace.Noise

theorem eq4_low_cut : Eq4Low Smoothing.cut := eq4_low fun s _ hε => target_le Smoothing.cut s hε

/-- Every halfspace beats the Gaussian at every sufficiently high degree. -/
theorem high : Cutoff.High :=
  high_of_low rigidity Smoothing.cut eq4_low_cut (eleven _) (mixed _) (transverse _)

/-- Together with the fixed degrees: high degree or small coefficients. -/
theorem goal : Cutoff.Goal := goal_of_high_fixed high Fix.fixed

#print axioms high
#print axioms goal
end Halfspace.Noise
