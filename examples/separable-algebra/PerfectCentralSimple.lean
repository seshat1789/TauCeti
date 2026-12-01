import PerfectEnvelope
import TauCeti.Algebra.CentralSimple.Opposite

namespace HochschildLift

theorem exists_separabilityIdempotent_centralSimple (K A : Type*) [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e :=
  exists_separabilityIdempotent_of_envelope (IsSimpleRing.mulLeftRight_bijective K A)

end HochschildLift
