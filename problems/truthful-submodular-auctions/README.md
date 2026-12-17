# Truthful constant approximation for submodular combinatorial auctions

Status: open

**Target.** For n bidders with private normalized monotone submodular valuations on m items, design a universally truthful mechanism obtaining a constant factor of maximum welfare in expectation, with worst-case communication polynomial in n, m and the valuation bit length, or prove this impossible. Each fixed random seed must be dominant-strategy truthful for all reports. Local computation is unrestricted. See [TCS-6632](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6632).

**Prior art (source checks).** [Rubinstein–Singla, Theorem 1.2](https://arxiv.org/abs/2610.17517) gives O(log log m) for XOS valuations, including submodular, in both offline and random-order settings. [Qiu–Rubinstein's reported lower bound](https://beta.prove2.me/missions/The_Limits_of_Posted_Prices_in_Random-Order_Combinatorial_Auctions) concerns online full-revelation posted prices for XOS. Check the actual hard valuations before using it as a barrier here.

**Plan (argument to test).** Exploit diminishing returns to account for underpriced sales by using demands on a random sample. Explore offline menus that can condition on richer information than sequential posted prices, while verifying incentives for each fixed seed.

**Change of approach (argument).** Use fallback offers and pairwise independence instead of estimating one common price vector. Partition items into fallback and final goods. Fix a bidder subset R for each fallback good and generate a nonnegative menu price for each member independently of that member's report, using only bids within R. Require disjoint demand on fallback goods even after adding arbitrary final offers (e.g. post a fixed price to the first interested bidder in R, all earlier uninterested members also have the option, later members blocked). For bidder i's price on final item j, bound each rival k's willingness using only k's fallback offers whose R omits i. Hence this bound can be computed without i. Test welfare and communication before treating as progress toward the target.
