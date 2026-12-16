# Every family records assumptions and guarantees separately, then matches them

A conventional checker goes straight from pattern to warning. Each Fracture family must instead emit Assumptions and Guarantees as data, including satisfied ones, and derive Findings only by comparing them. This costs memory and code, but it is the product: the graph, explanations, "what guarantees exist" and future cross-library matching all read those records.
