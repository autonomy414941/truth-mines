# Deterministic linearizable set agreement

Status: open

Target [de Azevedo Piovezan, Hadzilacos and Toueg, OPODIS 2019, §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.16/LIPIcs.OPODIS.2019.16.pdf#page=14). Can every deterministic linearizable set agreement object for n > k be used to solve a strictly stronger task than (n,k)-set agreement? Include the port-sensitive case (3,2).

Argument to test. Restrict to one distinct value per port, and try to embed all solo replies in a schedule by induction. In the absence of consensus, test one isolated port competing with a deterministic sequence on all the other ports. A cut at which both get their solo observations would extend the induction. Need to handle cuts where both observations change and port reuse.
