import Submission

example : EndStatement.ThreeSum.SolvedInTime
    ((9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001) :=
  Race.bound

example : (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (18189896065625534032 : Rat) / 10000000000000000000 := Race.beatsLeaderboard

example : (9999999999999999999999690751502664301710 : Rat) / 5497557528813352946000978989605400000001 <
    (9094948027 : Rat) / 5000000000 := Race.belowTarget

#check Race.bound
#check Race.beatsLeaderboard
#check Race.belowTarget
#print axioms Race.bound
#print axioms Race.beatsLeaderboard
#print axioms Race.belowTarget
