import base64
import datetime
from io import BytesIO
import json
import subprocess
import time
import urllib.parse
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import build
import landscape
import refresh
import venues


class ArxivOaiAndDataCiteTests(unittest.TestCase):
    def test_datacite_zenodo_registered_feed_dedupes_versions_and_requires_full_window(self):
        concept = {
            "id": "10.5281/zenodo.24761029",
            "attributes": {
                "doi": "10.5281/zenodo.24761029",
                "titles": [{"title": "A Hadamard Matrix of Order 2396"}],
                "descriptions": [{"description": "An older concept record."}],
                "registered": "2026-12-02T20:55:30Z",
            },
        }
        version = {
            "id": "10.5281/zenodo.24761030",
            "attributes": {
                "doi": "10.5281/zenodo.24761030",
                "titles": [{"title": "A Hadamard Matrix of Order 2396"}],
                "descriptions": [{"description": "We construct a Hadamard matrix of order 2396."}],
                "registered": "2026-12-02T20:55:29Z",
                "relatedIdentifiers": [{"relationType": "IsVersionOf", "relatedIdentifier": "10.5281/zenodo.24761029", "relatedIdentifierType": "DOI"}],
            },
        }
        partial = {
            "id": "10.5281/zenodo.99999999",
            "attributes": {
                "doi": "10.5281/zenodo.99999999",
                "titles": [{"title": "Hadamard matrices with order 239"}],
                "descriptions": [{"description": "An unrelated partial example."}],
                "registered": "2026-12-02T20:58:00Z",
            },
        }
        next_url = "https://api.datacite.org/dois?cursor=next"
        calls = []

        def fake_http(url, _headers, _timeout):
            calls.append(url)
            if len(calls) == 1:
                parsed = urllib.parse.urlparse(url)
                query = urllib.parse.parse_qs(parsed.query)
                self.assertEqual(query["prefix"], ["10.5281"])
                self.assertEqual(query["page[size]"], ["1000"])
                self.assertEqual(query["page[cursor]"], ["*"])
                self.assertIn("registered", query["query"][0])
                return venues.HttpResponse(200, json.dumps({"data": [concept], "links": {"next": next_url}}))
            self.assertEqual(url, next_url)
            return venues.HttpResponse(200, json.dumps({"data": [version, partial], "links": {"next": None}}))

        result = venues.fetch_datacite_registered_window(
            [("hadamard-conjecture", '"Hadamard matrix" 2396')],
            "2026-12-02T18:00:00Z",
            "2026-12-03T00:00:00Z",
            http_get=fake_http,
        )
        self.assertEqual(result.status, "ok")
        self.assertTrue(result.complete)
        self.assertEqual(len(result.items), 1)
        self.assertEqual(result.items[0]["problem_id"], "hadamard-conjecture")
        self.assertEqual(result.items[0]["url"], "https://doi.org/10.5281/zenodo.24761030")
        self.assertEqual(result.items[0]["date"], "2026-12-02")
        self.assertEqual(result.items[0]["extra_urls"], ["https://doi.org/10.5281/zenodo.24761029"])
        self.assertEqual(len(calls), 2)

        calls.clear()
        def failed_page(url, _headers, _timeout):
            calls.append(url)
            if len(calls) == 1:
                return venues.HttpResponse(200, json.dumps({"data": [concept], "links": {"next": next_url}}))
            return venues.HttpResponse(503, "")
        failed = venues.fetch_datacite_registered_window(
            [("hadamard-conjecture", '"Hadamard matrix" 2396')],
            "2026-12-02T18:00:00Z",
            "2026-12-03T00:00:00Z",
            http_get=failed_page,
        )
        self.assertFalse(failed.complete)
        self.assertEqual(failed.status, "error")
        self.assertEqual(failed.items, [])

    def test_datacite_is_part_of_keeps_distinct_works_under_one_container(self):
        items = [
            {
                "id": f"10.5281/zenodo.{doi}",
                "attributes": {
                    "registered": "2026-12-02T20:55:29Z",
                    "titles": [{"title": f"Group theory conjecture {doi}"}],
                    "relatedIdentifiers": [
                        {"relationType": "IsPartOf", "relatedIdentifier": "10.5281/zenodo.91000"}
                    ],
                },
            }
            for doi in (91001, 91002)
        ]
        feed = venues.fetch_datacite_registered_window(
            [("group-theory", '"Group theory" conjecture')],
            "2026-12-02T18:00:00Z", "2026-12-03T00:00:00Z",
            http_get=lambda *_: json.dumps({"data": items}),
        )
        self.assertEqual({row["concept_doi"] for row in feed.items},
                         {"10.5281/zenodo.91001", "10.5281/zenodo.91002"})
        self.assertEqual([row["extra_urls"] for row in feed.items], [[], []])

    def test_datacite_keeps_completed_chunks_and_caps_a_backlog_pass(self):
        calls = []

        def fake_http(url, _headers, _timeout):
            query = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["query"][0]
            calls.append(query)
            return json.dumps({"data": []})

        result = venues.fetch_datacite_registered_window(
            [], "2026-12-01T00:00:00Z", "2026-12-06T00:00:00Z", http_get=fake_http,
        )
        self.assertEqual(result.status, "ok")
        self.assertFalse(result.complete)
        self.assertEqual(result.covered_until, "2026-12-04T00:00:00Z")
        self.assertEqual(len(calls), 12)
        self.assertEqual(calls[:2], [
            "registered:[2026-12-01T00:00:00Z TO 2026-12-01T06:00:00Z]",
            "registered:[2026-12-01T06:00:00Z TO 2026-12-01T12:00:00Z]",
        ])
        self.assertEqual(calls[-1], "registered:[2026-12-03T18:00:00Z TO 2026-12-04T00:00:00Z]")

    def test_datacite_merges_version_and_concept_across_chunks(self):
        version = {"id": "10.5281/zenodo.92102", "attributes": {
            "registered": "2026-12-02T05:59:59Z",
            "titles": [{"title": "New results in group theory"}],
            "relatedIdentifiers": [{"relationType": "IsVersionOf", "relatedIdentifier": "10.5281/zenodo.92101"}],
        }}
        concept = {"id": "10.5281/zenodo.92101", "attributes": {
            "registered": "2026-12-02T06:00:00Z", "titles": version["attributes"]["titles"],
        }}
        pages = iter([{"data": [version]}, {"data": [concept]}])
        result = venues.fetch_datacite_registered_window(
            [("group-theory", '"group theory"')], "2026-12-02T00:00:00Z", "2026-12-02T12:00:00Z",
            http_get=lambda *_: json.dumps(next(pages)),
        )
        row, = result.items
        self.assertEqual(row["url"], "https://doi.org/10.5281/zenodo.92102")
        self.assertEqual(row["extra_urls"], ["https://doi.org/10.5281/zenodo.92101"])

    def test_empty_drift_cache_entries_are_retried_and_not_rewritten(self):
        query, date = '"Open algebra problem"', "2026-11-03"
        arxiv_atom_empty = '<feed xmlns="http://www.w3.org/2005/Atom"></feed>'
        cases = (
            (venues.fetch_arxiv_drift, "arxiv_drift", "arxiv_drift", {"data": []}, None),
            (venues.fetch_arxiv_drift, "arxiv_drift", "arxiv_drift", arxiv_atom_empty, "export.arxiv.org"),
            (venues.fetch_openalex_or_crossref_drift, "openalex_drift", "openalex_drift", {"results": []}, None),
            (venues.fetch_openalex_or_crossref_drift, "openalex_drift", "openalex_drift",
             {"message": {"items": []}}, "api.crossref.org"),
            (venues.fetch_hexagon_drift, "hexagon_drift", "hexagon_drift", {"works": []}, None),
            (venues.fetch_palomar_drift, "palomar_drift", "palomar_drift:entries", {"entries": []}, None),
        )
        for fetch, namespace, key_prefix, payload, fallback in cases:
            with self.subTest(venue=namespace, fallback=fallback), TemporaryDirectory() as tmp:
                cache = Path(tmp)
                key = f"{key_prefix}:{query.lower()}:{date}"
                calls = []

                def fake_http(url, _headers, _timeout):
                    calls.append(url)
                    if fallback and fallback not in url:
                        return venues.HttpResponse(503, "")
                    body = payload if isinstance(payload, str) else json.dumps(payload)
                    return venues.HttpResponse(200, body)

                for attempt in range(3):
                    if attempt == 1:
                        venues.write_venue_cache(cache, namespace, key, {"status": "ok", "items": []})
                        cache_file, = (cache / namespace).glob("*.json")
                        cache_file_before = cache_file.read_bytes()
                    response = fetch(query, date, http_get=fake_http, cache_dir=cache)
                    self.assertEqual(response.status, "fallback_ok" if fallback else "ok")
                    self.assertEqual(response.items, [])
                    self.assertTrue(response.fetched_at)
                    self.assertEqual(len(calls), (attempt + 1) * (2 if fallback else 1))
                    if attempt == 0:
                        self.assertEqual(list(cache.rglob("*.json")), [])
                    else:
                        self.assertEqual(cache_file.read_bytes(), cache_file_before)

    def test_zenodo_empty_cache_is_bypassed(self):
        with TemporaryDirectory() as tmp:
            key = 'zenodo_drift:"hadamard matrix of order 2396":2026-11-03'
            cache = Path(tmp)
            venues.write_venue_cache(
                cache, "zenodo_drift", key,
                {"status": "ok", "backend": "zenodo", "items": [], "error": ""},
            )
            calls = []
            payload = {"hits": {"hits": [{
                "id": 24761030, "conceptrecid": "24761029", "doi": "10.5281/zenodo.24761030",
                "conceptdoi": "10.5281/zenodo.24761029", "metadata": {
                    "title": "A Hadamard Matrix of Order 2396", "publication_date": "2020-01-01",
                    "description": "We construct a Hadamard matrix of order 2396.",
                },
            }]}}
            def fake_http(url, _headers, _timeout):
                calls.append(url)
                return venues.HttpResponse(200, json.dumps(payload))
            result = venues.fetch_zenodo_drift(
                '"Hadamard matrix of order 2396"', "2026-11-03", http_get=fake_http,
                cache_dir=cache, pause=0,
            )
            self.assertEqual(len(calls), 1)
            self.assertEqual(len(result.items), 1)
            self.assertTrue(result.fetched_at)

    def test_oai_pmh_paginates_filters_30_fields_and_round_robins(self):
        page1 = """<?xml version="1.0" encoding="UTF-8"?>
<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
  <ListRecords>
    <record>
      <header>
        <identifier>oai:arXiv.org:2611.90001</identifier>
        <datestamp>2026-11-29</datestamp>
      </header>
      <metadata>
        <arXiv xmlns="http://arxiv.org/OAI/arXiv/">
          <id>2611.90001</id>
          <created>2026-11-28</created>
          <title>Open questions in model theory of exponential fields</title>
          <categories>math.LO math.AC</categories>
          <abstract>We formulate a new conjecture on decidability of exponential fields.</abstract>
        </arXiv>
      </metadata>
    </record>
    <record>
      <header status="deleted">
        <identifier>oai:arXiv.org:2611.90002</identifier>
        <datestamp>2026-11-29</datestamp>
      </header>
    </record>
    <record>
      <header>
        <identifier>oai:arXiv.org:2611.90003</identifier>
        <datestamp>2026-11-29</datestamp>
      </header>
      <metadata>
        <arXiv xmlns="http://arxiv.org/OAI/arXiv/">
          <id>2611.90003</id>
          <created>2026-11-28</created>
          <title>General mathematics conjecture</title>
          <categories>math.GM</categories>
          <abstract>We pose an open problem in general mathematics.</abstract>
        </arXiv>
      </metadata>
    </record>
    <record>
      <header>
        <identifier>oai:arXiv.org:2611.90004</identifier>
        <datestamp>2026-11-29</datestamp>
      </header>
      <metadata>
        <arXiv xmlns="http://arxiv.org/OAI/arXiv/">
          <id>2611.90004</id>
          <created>2026-11-28</created>
          <title>A complete proof of a famous conjecture</title>
          <categories>math.PR</categories>
          <abstract>We prove the conjecture completely for all random graphs.</abstract>
        </arXiv>
      </metadata>
    </record>
    <record>
      <header>
        <identifier>oai:arXiv.org:2007.00001</identifier>
        <datestamp>2026-11-29</datestamp>
      </header>
      <metadata>
        <arXiv xmlns="http://arxiv.org/OAI/arXiv/">
          <id>2007.00001</id>
          <created>2020-07-01</created>
          <title>Revised old paper posing an open problem</title>
          <categories>math.FA</categories>
          <abstract>We pose an open problem in Banach space theory.</abstract>
        </arXiv>
      </metadata>
    </record>
    <resumptionToken>tok-page-2</resumptionToken>
  </ListRecords>
</OAI-PMH>"""

        page2 = """<?xml version="1.0" encoding="UTF-8"?>
<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
  <ListRecords>
    <record>
      <header>
        <identifier>oai:arXiv.org:2611.90005</identifier>
        <datestamp>2026-11-30</datestamp>
      </header>
      <metadata>
        <arXiv xmlns="http://arxiv.org/OAI/arXiv/">
          <id>2611.90005</id>
          <created>2026-11-29</created>
          <title>Spectral gaps in quantum spin chains</title>
          <categories>math-ph math.SP</categories>
          <abstract>It remains open whether the spectral gap closes uniformly.</abstract>
        </arXiv>
      </metadata>
    </record>
    <record>
      <header>
        <identifier>oai:arXiv.org:2611.90006</identifier>
        <datestamp>2026-11-30</datestamp>
      </header>
      <metadata>
        <arXiv xmlns="http://arxiv.org/OAI/arXiv/">
          <id>2611.90006</id>
          <created>2026-11-29</created>
          <title>Optimal control on Riemannian manifolds</title>
          <categories>math.OC</categories>
          <abstract>We ask whether the Bang-Bang principle holds for every sub-Riemannian metric.</abstract>
        </arXiv>
      </metadata>
    </record>
  </ListRecords>
</OAI-PMH>"""

        seen_urls = []
        pauses = []

        def fake_http(url, _headers, _timeout):
            seen_urls.append(url)
            if "resumptionToken=tok-page-2" in url:
                return venues.HttpResponse(200, page2)
            return venues.HttpResponse(200, page1)

        now = datetime.datetime(2026, 12, 2, 0, 0, tzinfo=datetime.timezone.utc)
        res = venues.fetch_arxiv_recent_open_problems(
            days=45,
            max_entries=10,
            now=now,
            http_get=fake_http,
            sleep=pauses.append,
            oai_pause=1.5,
        )
        self.assertEqual(res.status, "ok")
        self.assertEqual(res.backend, "oai_pmh")
        self.assertEqual(len(seen_urls), 2)
        self.assertEqual(pauses, [1.5])
        by_id = {item["id"]: item for item in res.items}
        self.assertEqual(set(by_id), {"arxiv-2611.90001", "arxiv-2611.90005", "arxiv-2611.90006"})
        self.assertEqual(by_id["arxiv-2611.90001"]["area"], "math.LO")
        # math-ph normalizes to canonical math.MP.
        self.assertEqual(by_id["arxiv-2611.90005"]["area"], "math.MP")
        self.assertEqual(by_id["arxiv-2611.90006"]["area"], "math.OC")

    def test_oai_pmh_failure_falls_back_to_datacite(self):
        seen_urls = []

        def fake_http(url, _headers, _timeout):
            seen_urls.append(url)
            if "oai2" in url:
                return venues.HttpResponse(503, "Service Unavailable")
            if "math.LO" in url:
                return venues.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "data": [
                                {
                                    "id": "10.48550/arxiv.2612.01938",
                                    "attributes": {
                                        "created": "2026-12-01T07:00:00Z",
                                        "titles": [{"title": "Universal theory of exponential fields"}],
                                        "descriptions": [
                                            {
                                                "descriptionType": "Abstract",
                                                "description": "It remains open whether T2 axiomatizes the full theory.",
                                            }
                                        ],
                                        "subjects": [{"subject": "math.LO"}],
                                    },
                                }
                            ]
                        }
                    ),
                )
            return venues.HttpResponse(200, json.dumps({"data": []}))

        now = datetime.datetime(2026, 12, 2, 0, 0, tzinfo=datetime.timezone.utc)
        res = venues.fetch_arxiv_recent_open_problems(
            categories=("math.LO", "math.OC"),
            days=45,
            max_entries=10,
            now=now,
            http_get=fake_http,
        )
        self.assertEqual(res.status, "fallback_ok")
        self.assertEqual(res.backend, "datacite")
        self.assertIn("503", res.error)
        self.assertEqual([item["id"] for item in res.items], ["arxiv-2612.01938"])
        self.assertEqual(res.items[0]["area"], "math.LO")
        self.assertTrue(any("api.datacite.org/dois" in u and "prefix=10.48550" in u for u in seen_urls))


class DriftVenueTests(unittest.TestCase):
    def test_arxiv_drift_datacite_primary_and_cache(self):
        calls = []

        def fake_http(url, _headers, _timeout):
            calls.append(url)
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "data": [
                            {
                                "id": "10.48550/arxiv.2611.77777",
                                "attributes": {
                                    "created": "2026-11-28T00:00:00Z",
                                    "titles": [{"title": "New bound on Rado's boundedness conjecture"}],
                                    "descriptions": [{"descriptionType": "Abstract", "description": "Sharper bound."}],
                                },
                            },
                            {
                                "id": "10.48550/arxiv.2611.88888",
                                "attributes": {
                                    "created": "2026-11-29T00:00:00Z",
                                    "titles": [{"title": "Unrelated astrophysics survey"}],
                                    "descriptions": [{"descriptionType": "Abstract", "description": "No match."}],
                                },
                            },
                        ]
                    }
                ),
            )

        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            first = venues.fetch_arxiv_drift(
                '"Rado\'s boundedness conjecture"',
                "2025-01-01",
                http_get=fake_http,
                cache_dir=cache_dir,
            )
            self.assertEqual(first.status, "ok")
            self.assertEqual(first.backend, "datacite")
            self.assertEqual(len(first.items), 1)
            self.assertEqual(first.items[0]["url"], "https://arxiv.org/abs/2611.77777")
            self.assertEqual(len(calls), 1)

            # Second call serves from 24h local cache without calling http_get again.
            second = venues.fetch_arxiv_drift(
                '"Rado\'s boundedness conjecture"',
                "2025-01-01",
                http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("cache should satisfy repeat lookup")),
                cache_dir=cache_dir,
            )
            self.assertEqual(second, first)

    def test_zenodo_drift_concept_grouping_strict_matching_and_pause(self):
        pauses = []

        def fake_http(url, _headers, _timeout):
            self.assertIn("zenodo.org/api/records", url)
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "hits": {
                            "hits": [
                                {
                                    "id": 24713080,
                                    "conceptrecid": "24713079",
                                    "doi": "10.5281/zenodo.24713080",
                                    "conceptdoi": "10.5281/zenodo.24713079",
                                    "doi_url": "https://doi.org/10.5281/zenodo.24713080",
                                    "links": {"self_html": "https://zenodo.org/records/24713080"},
                                    "metadata": {
                                        "title": "Formal proof of Fox-Kleitman Rado boundedness",
                                        "publication_date": "2026-12-02",
                                        "description": "Lean 4 verification of Fox-Kleitman Rado conjecture.",
                                    },
                                },
                                {
                                    "id": 24713081,
                                    "conceptrecid": "24713079",
                                    "doi": "10.5281/zenodo.24713081",
                                    "metadata": {
                                        "title": "Duplicate concept version Fox-Kleitman Rado",
                                        "publication_date": "2026-12-01",
                                    },
                                },
                                {
                                    "id": 99999999,
                                    "conceptrecid": "99999998",
                                    "doi": "10.5281/zenodo.99999999",
                                    "metadata": {
                                        "title": "Unrelated biology dataset",
                                        "publication_date": "2026-12-02",
                                        "description": "No mention of target.",
                                    },
                                },
                            ]
                        }
                    }
                ),
            )

        res = venues.fetch_zenodo_drift(
            '"Fox-Kleitman" Rado',
            "2025-01-01",
            http_get=fake_http,
            sleep=pauses.append,
            pause=2.5,
        )
        self.assertEqual(res.status, "ok")
        self.assertEqual(res.backend, "zenodo")
        self.assertEqual(pauses, [2.5])
        self.assertEqual(len(res.items), 1)
        self.assertEqual(res.items[0]["url"], "https://doi.org/10.5281/zenodo.24713080")
        self.assertIn("https://doi.org/10.5281/zenodo.24713079", res.items[0]["extra_urls"])

    def test_hexagon_drift_extracts_arxiv_doi_and_comments_urls(self):
        def fake_http(url, _headers, _timeout):
            self.assertIn("hexagonmath.org/api/v1/works", url)
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "works": [
                            {
                                "identifier": "2612.00088",
                                "title": "Lean formalization of Ben Green Problem 88",
                                "abstract": "Resolves Green problem 88 via Lean 4.",
                                "subject": "math.CO",
                                "publishedAt": "2026-12-01 10:00:00",
                                "arxivId": "2612.00188",
                                "doi": None,
                                "comments": "Verified archive at https://doi.org/10.5281/zenodo.88888888.",
                                "links": {"record": "https://hexagonmath.org/abs/2612.00088v1"},
                            },
                            {
                                "identifier": "2612.00184",
                                "title": "Point-Density Thermodynamics",
                                "abstract": "Unrelated statistical mechanics.",
                                "subject": "math-ph",
                                "publishedAt": "2026-12-02 05:30:55",
                                "links": {"record": "https://hexagonmath.org/abs/2612.00184v1"},
                            },
                        ]
                    }
                ),
            )

        res = venues.fetch_hexagon_drift('"Green Problem 88"', "2025-01-01", http_get=fake_http)
        self.assertEqual(res.status, "ok")
        self.assertEqual(res.backend, "hexagon")
        self.assertEqual(len(res.items), 1)
        item = res.items[0]
        self.assertEqual(item["url"], "https://hexagonmath.org/abs/2612.00088v1")
        self.assertEqual(item["date"], "2026-12-01")
        self.assertIn("https://arxiv.org/abs/2612.00188", item["extra_urls"])
        self.assertIn("https://doi.org/10.5281/zenodo.88888888", item["extra_urls"])

    def test_hexagon_long_query_uses_bounded_search_and_full_local_match(self):
        prefix = "Szekeres conjecture on geometric line arrangements"
        query = f'"{prefix} with disjoint colour classes"'

        def request(url, _headers, _timeout):
            search_term, = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)["q"]
            if len(search_term.encode("utf-8")) > 45:
                return venues.HttpResponse(400, '{"error":"q exceeds the database search-pattern limit"}')
            self.assertTrue(prefix.startswith(search_term))
            return json.dumps({"works": [
                {"identifier": "2612.00001", "title": query.strip('"')},
                {"identifier": "2612.00002", "title": f"{prefix} without a colouring"},
            ]})

        result = venues.fetch_hexagon_drift(query, "2026-11-01", http_get=request)
        self.assertEqual(result.status, "ok")
        self.assertEqual([item["title"] for item in result.items], [query.strip('"')])

    def test_hexagon_drift_feed_matches_all_problems_across_cursor_pages(self):
        queries = [("geometry", '"Lovasz conjecture"'), ("groups", '"Group algebra"'),
                   ("geometry", '"line arrangements"')]
        cursors = []

        def request(url, _headers, _timeout):
            params = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
            self.assertNotIn("q", params)
            cursor = params.get("cursor", [None])[0]
            cursors.append(cursor)
            if cursor is None:
                return json.dumps({
                    "works": [{"identifier": "2612.00001", "title": "Group algebra conjecture", "arxivId": "2612.00003"}],
                    "page": {"has_more": True, "next_cursor": "after-first"},
                })
            return json.dumps({
                "works": [{"identifier": "2612.00002", "title": "The Lovász conjecture",
                           "abstract": "A result for line arrangements.", "publishedAt": "2026-12-02"}],
                "page": {"has_more": False},
            })

        result = venues.fetch_hexagon_drift_feed(queries, http_get=request)
        self.assertEqual(cursors, [None, "after-first"])
        self.assertEqual(result.status, "ok")
        self.assertTrue(result.complete)
        self.assertTrue(result.fetched_at)
        self.assertEqual([(item["problem_id"], item["title"]) for item in result.items], [
            ("groups", "Group algebra conjecture"), ("geometry", "The Lovász conjecture"),
        ])
        self.assertEqual(result.items[0]["extra_urls"], ["https://arxiv.org/abs/2612.00003"])
        self.assertEqual(result.items[1]["date"], "2026-12-02")

    def test_hexagon_drift_feed_keeps_hits_when_a_later_page_fails(self):
        def request(url, _headers, _timeout):
            if "cursor=" in url:
                return venues.HttpResponse(503, "")
            return json.dumps({
                "works": [{"identifier": "2612.00001", "title": "Group algebra conjecture"}],
                "page": {"has_more": True, "next_cursor": "after-first"},
            })

        result = venues.fetch_hexagon_drift_feed([("groups", '"Group algebra"')], http_get=request)
        self.assertEqual(result.status, "error")
        self.assertFalse(result.complete)
        self.assertIn("503", result.error)
        self.assertEqual([item["problem_id"] for item in result.items], ["groups"])

    def test_hexagon_drift_feed_reuses_complete_catalog_cache_from_hexagon_works(self):
        calls = 0

        def request(url, _headers, _timeout):
            nonlocal calls
            calls += 1
            return json.dumps({
                "works": [{"identifier": "2612.00001", "title": "Group algebra conjecture", "publishedAt": "2026-12-02"}],
                "page": {"has_more": False},
            })

        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            works = venues.fetch_hexagon_works(max_works=2500, http_get=request, cache_dir=cache_dir)
            self.assertEqual(works.status, "ok")
            self.assertTrue(works.complete)
            self.assertEqual(calls, 1)

            feed = venues.fetch_hexagon_drift_feed(
                [("groups", '"Group algebra"')],
                http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("expected complete catalog cache hit")),
                cache_dir=cache_dir,
            )
            self.assertEqual(feed.status, "ok")
            self.assertTrue(feed.complete)
            self.assertEqual([item["problem_id"] for item in feed.items], ["groups"])

    def test_openalex_uses_env_key_and_waits_for_retry_after_before_trying_again(self):
        now = 100.0
        openalex_calls = []
        pauses = []

        def request(url, _headers, _timeout):
            if urllib.parse.urlsplit(url).hostname == "api.openalex.org":
                params = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
                self.assertEqual(params["api_key"], ["fixture-key"])
                openalex_calls.append(now)
                if len(openalex_calls) == 1:
                    return venues.HttpResponse(429, "", {"Retry-After": "4"})
                return venues.HttpResponse(200, '{"results": []}')
            return venues.HttpResponse(200, '{"message": {"items": []}}')

        with (
            mock.patch.dict("os.environ", {"OPENALEX_API_KEY": " fixture-key "}),
            mock.patch.object(venues, "_OPENALEX_BACKOFF_UNTIL", 0.0),
            mock.patch.object(venues, "default_http_request", side_effect=request),
            mock.patch.object(venues.time, "monotonic", side_effect=lambda: now),
            mock.patch.object(venues.time, "sleep", side_effect=pauses.append),
        ):
            self.assertEqual(venues.fetch_openalex_or_crossref_drift("first", "2025-01-01", cache_dir=None).backend, "crossref")
            now += 3
            self.assertEqual(venues.fetch_openalex_or_crossref_drift("second", "2025-01-01", cache_dir=None).backend, "crossref")
            now += 2
            self.assertEqual(venues.fetch_openalex_or_crossref_drift("third", "2025-01-01", cache_dir=None).backend, "openalex")

        self.assertEqual(openalex_calls, [100.0, 105.0])
        self.assertEqual(len(pauses), 4)
        self.assertTrue(all(delay > 0 for delay in pauses))

    def test_crossref_retries_after_a_bounded_pause(self):
        replies = iter([
            venues.HttpResponse(503, ""),
            venues.HttpResponse(429, "", {"retry-after": "7200"}),
            venues.HttpResponse(200, '{"message": {"items": []}}'),
        ])
        with (
            mock.patch.object(venues, "default_http_request", side_effect=lambda *_: next(replies)),
            mock.patch.object(venues.time, "sleep") as pause,
        ):
            result = venues.fetch_openalex_or_crossref_drift("first", "2025-01-01", api_key="", cache_dir=None)
        self.assertEqual(result.status, "fallback_ok")
        self.assertEqual(result.backend, "crossref")
        polite_pause, retry_pause = [call.args[0] for call in pause.call_args_list]
        self.assertGreaterEqual(polite_pause, 1.0)
        self.assertGreater(retry_pause, polite_pause)
        self.assertLessEqual(retry_pause, 60.0)

    def test_openalex_429_falls_back_to_crossref_and_filters_future_dates_and_noise(self):
        seen_urls = []

        def fake_http(url, _headers, _timeout):
            seen_urls.append(url)
            if "api.openalex.org" in url:
                return venues.HttpResponse(429, "Too Many Requests")
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "message": {
                            "items": [
                                {
                                    "DOI": "10.1000/ramsey-new",
                                    "URL": "https://doi.org/10.1000/ramsey-new",
                                    "title": ["Improved upper bound for Ramsey number R(5,5)"],
                                    "published-online": {"date-parts": [[2026, 11, 12]]},
                                    "created": {"date-time": "2026-11-12T08:00:00Z"},
                                },
                                {
                                    "DOI": "10.5705/ss.202025.0212",
                                    "URL": "https://doi.org/10.5705/ss.202025.0212",
                                    "title": ["Unrelated time series model"],
                                    "published": {"date-parts": [[2029]]},
                                    "created": {"date-time": "2026-06-03T07:44:47Z"},
                                },
                            ]
                        }
                    }
                ),
            )

        res = venues.fetch_openalex_or_crossref_drift(
            'Ramsey number R(5,5)',
            "2024-08-29",
            http_get=fake_http,
        )
        self.assertEqual(res.status, "fallback_ok")
        self.assertEqual(res.backend, "crossref")
        self.assertIn("429", res.error)
        self.assertEqual(len(seen_urls), 2)
        self.assertEqual(len(res.items), 1)
        self.assertEqual(res.items[0]["url"], "https://doi.org/10.1000/ramsey-new")
        self.assertEqual(res.items[0]["date"], "2026-11-12")

    def test_zenodo_filters_description_only_cranks_keeps_title_matches_and_excludes_self_repo(self):
        # Title relevance helper distinguishes real titles from description-only crank dumps.
        self.assertTrue(venues.query_matches_title('"Fox-Kleitman" Rado', "Formal proof of Fox-Kleitman Rado boundedness"))
        self.assertTrue(
            venues.query_matches_title(
                '"Conway\'s 99-graph problem"',
                "Conway's 99-Graph Problem (srg(99,14,1,2)): Galois-Spectral & Pure-RUP LRAT Certificates",
            )
        )
        self.assertTrue(
            venues.query_matches_title(
                '"Erdos-Straus conjecture" verified',
                "Minimal Auxiliary Covering Sets for the Erdős–Straus Conjecture",
            )
        )
        self.assertFalse(
            venues.query_matches_title(
                '"Birch and Swinnerton-Dyer"',
                "The Totality Theorem: Resolution of the Closed Universe Paradox through Observer-Universe Equivalence",
            )
        )
        self.assertFalse(
            venues.query_matches_title(
                '"Hodge conjecture"',
                "The Totality Theorem: Resolution of the Closed Universe Paradox through Observer-Universe Equivalence",
            )
        )
        self.assertFalse(
            venues.query_matches_title(
                '"P vs NP"',
                "The Totality Theorem: Resolution of the Closed Universe Paradox through Observer-Universe Equivalence",
            )
        )
        self.assertFalse(
            venues.query_matches_title(
                '"Schanuel\'s conjecture"',
                "Master Theoretical Monograph on Nafat's Conjecture: Structural Hierarchy and Proof Architecture",
            )
        )
        self.assertTrue(venues.query_matches_title("Ramsey R(5,5)", "Upper bound for Ramsey R(5,5)"))
        self.assertFalse(venues.query_matches_title("Ramsey R(5,5)", "Upper bound for Ramsey numbers"))
        self.assertTrue(venues.query_matches_title("Collatz", "Generalized Collatz Cycles"))
        self.assertFalse(venues.query_matches_title('"Hodge conjecture"', ""))

        payload = {
            "hits": {
                "hits": [
                    {
                        "id": 24746090,
                        "conceptrecid": "24746089",
                        "doi": "10.5281/zenodo.24746090",
                        "metadata": {
                            "title": "The Totality Theorem: Resolution of the Closed Universe Paradox",
                            "publication_date": "2026-12-02",
                            "description": "Resolves Birch and Swinnerton-Dyer, Hodge conjecture, and Conway's 99-graph problem.",
                        },
                    },
                    {
                        "id": 24754231,
                        "conceptrecid": "24754230",
                        "doi": "10.5281/zenodo.24754231",
                        "conceptdoi": "10.5281/zenodo.24754230",
                        "metadata": {
                            "title": "Conway's 99-Graph Problem notes in Truth Mines",
                            "publication_date": "2026-12-02",
                            "description": "Conway's 99-graph problem archived from Truth Mines.",
                        },
                    },
                    {
                        "id": 24754999,
                        "conceptrecid": "24754998",
                        "doi": "10.5281/zenodo.24754999",
                        "metadata": {
                            "title": "Conway's 99-Graph Problem archive via GitHub",
                            "publication_date": "2026-12-02",
                            "description": "Conway's 99-graph problem.",
                            "related_identifiers": [
                                {"identifier": "https://github.com/tomato414941/truth-mines/tree/v1.0"}
                            ],
                        },
                    },
                    {
                        "id": 24651258,
                        "conceptrecid": "24651257",
                        "doi": "10.5281/zenodo.24651258",
                        "metadata": {
                            "title": "Conway's 99-Graph Problem (srg(99,14,1,2)): LRAT Certificates",
                            "publication_date": "2026-11-29",
                            "description": "Computational certificates for Conway's 99-graph problem.",
                        },
                    },
                ]
            }
        }
        items = venues.parse_zenodo_records(payload, query='"Conway\'s 99-graph problem"')
        self.assertEqual([item["url"] for item in items], ["https://doi.org/10.5281/zenodo.24651258"])
        self.assertEqual(
            venues.parse_zenodo_records(payload, query='"Birch and Swinnerton-Dyer"'),
            [],
        )


class BroadCollectionFetcherTests(unittest.TestCase):
    def test_hexagon_works_paginates_cursor_and_normalizes_subjects(self):
        def fake_http(url, _headers, _timeout):
            if "cursor=cur2" in url:
                return venues.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "works": [
                                {
                                    "identifier": "2612.00002",
                                    "title": "Quantum spin system",
                                    "abstract": "We conjecture spectral gap positivity.",
                                    "subject": "math-ph",
                                    "publishedAt": "2026-12-01 09:00:00",
                                }
                            ],
                            "page": {"has_more": False, "next_cursor": None, "total": 2},
                        }
                    ),
                )
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "works": [
                            {
                                "identifier": "2612.00001",
                                "title": "Group algebra conjecture",
                                "abstract": "Open problem on solvable groups.",
                                "subject": "math.GR",
                                "publishedAt": "2026-12-02 10:00:00",
                            }
                        ],
                        "page": {"has_more": True, "next_cursor": "cur2", "total": 2},
                    }
                ),
            )

        res = venues.fetch_hexagon_works(max_works=10, page_size=1, http_get=fake_http)
        self.assertEqual(res.status, "ok")
        self.assertEqual(len(res.items), 2)
        self.assertEqual(landscape.count_hexagon_works_by_field(res.items), {"math.GR": 1, "math.MP": 1})

    def test_hexagon_works_retries_an_empty_catalog_cache(self):
        request = mock.Mock(return_value='{"works": []}')
        with TemporaryDirectory() as tmp:
            cache = Path(tmp)
            first = venues.fetch_hexagon_works(cache_dir=cache, http_get=request)
            self.assertEqual(first.status, "ok")
            self.assertTrue(first.complete)
            self.assertEqual(list(cache.rglob("*.json")), [])
            venues.write_venue_cache(cache, "hexagon_works", "hexagon_works:2500:100", {"items": []})
            request.return_value = '{"works": [{"identifier": "2612.00001", "title": "A new result"}]}'
            second = venues.fetch_hexagon_works(cache_dir=cache, http_get=request)
            self.assertEqual([item["title"] for item in second.items], ["A new result"])
            self.assertEqual(request.call_count, 2)

    def test_aimpl_index_parser_extracts_categories_and_slugs(self):
        sample_html = """<!DOCTYPE html>
<html><body>
<div class="editable" data-id="aimpl">
  <h2>Algebraic geometry</h2>
  <ul class="sortable category" data-category="Algebraic geometry">
    <li data-id="1"><div class="render"><a href="hilbertschemes/">Components of Hilbert schemes</a></div></li>
    <li data-id="2"><div class="render"><a href="brauermoduli/">Brauer groups &amp; obstruction problems</a></div></li>
  </ul>
  <h2>Logic</h2>
  <ul class="sortable category" data-category="Logic">
    <li data-id="3"><div class="render"><a href="settheory/">Forcing axioms</a></div></li>
  </ul>
</div>
</body></html>"""
        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            res = venues.fetch_aimpl_lists(
                http_get=lambda _u, _h, _t: venues.HttpResponse(200, sample_html),
                cache_dir=cache_dir,
            )
            self.assertEqual(res.status, "ok")
            self.assertEqual([item["id"] for item in res.items], ["aimpl-hilbertschemes", "aimpl-brauermoduli", "aimpl-settheory"])
            self.assertEqual(res.items[1]["title"], "Brauer groups & obstruction problems")
            self.assertEqual(res.items[0]["area"], "Algebraic geometry")
            self.assertEqual(res.items[0]["url"], "http://aimpl.org/hilbertschemes/")
            # 7d cache serves repeat calls offline.
            cached = venues.fetch_aimpl_lists(
                http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("should use 7d cache")),
                cache_dir=cache_dir,
            )
            self.assertEqual(cached.items, res.items)

    def test_mathoverflow_live_fetcher_filters_unaccepted_unescapes_and_honors_backoff(self):
        waits = []

        def fake_http(url, _headers, _timeout):
            if "page=1" in url:
                return venues.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "items": [
                                {
                                    "question_id": 518290,
                                    "title": "Laver table &amp; period 32?",
                                    "tags": ["open-problems", "lo.logic"],
                                    "score": 12,
                                    "creation_date": 1795893458,
                                    "link": "https://mathoverflow.net/questions/518290",
                                },
                                {
                                    "question_id": 518291,
                                    "title": "Already accepted question",
                                    "tags": ["open-problems", "nt.number-theory"],
                                    "accepted_answer_id": 518300,
                                    "score": 25,
                                    "link": "https://mathoverflow.net/questions/518291",
                                },
                            ],
                            "has_more": True,
                            "backoff": 4,
                            "quota_remaining": 200,
                        }
                    ),
                )
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "items": [
                            {
                                "question_id": 518280,
                                "title": "Open PDE regularity question",
                                "tags": ["open-problems", "ap.analysis-of-pdes"],
                                "score": 9,
                                "creation_date": 1795800000,
                                "link": "https://mathoverflow.net/questions/518280",
                            }
                        ],
                        "has_more": False,
                        "quota_remaining": 199,
                    }
                ),
            )

        res = venues.fetch_mathoverflow_open_problems(max_pages=2, http_get=fake_http, sleep=waits.append)
        self.assertEqual(res.status, "ok")
        self.assertEqual(waits, [4])
        self.assertEqual([item["id"] for item in res.items], ["mo-518290", "mo-518280"])
        self.assertEqual(res.items[0]["title"], "Laver table & period 32?")
        self.assertEqual(res.items[0]["area"], "lo.logic")

    def test_kourovka_status_lookup(self):
        payload = {
            "data": {
                "attributes": {
                    "version": "51",
                    "updated": "2026-12-01T11:03:09.000Z",
                    "titles": [{"title": "Unsolved Problems in Group Theory. The Kourovka Notebook"}],
                }
            }
        }
        res = venues.fetch_kourovka_status(http_get=lambda _u, _h, _t: venues.HttpResponse(200, json.dumps(payload)))
        self.assertEqual(res.status, "ok")
        self.assertEqual(res.items[0]["version"], "51")
        self.assertEqual(res.items[0]["updated"], "2026-12-01")

    def test_erdos_problems_yaml_falls_back_to_gh_api_on_429(self):
        sample_yaml = '- number: "1"\n  status:\n    state: "solved"\n'
        encoded = base64.b64encode(sample_yaml.encode("utf-8")).decode("ascii")

        def fake_gh(cmd, **_kwargs):
            self.assertIn("repos/teorth/erdosproblems/contents/data/problems.yaml", cmd)
            return type("P", (), {"stdout": json.dumps({"encoding": "base64", "content": encoded})})()

        res = venues.fetch_erdos_problems_yaml(
            http_get=lambda _u, _h, _t: venues.HttpResponse(429, "rate limited"),
            gh_runner=fake_gh,
        )
        self.assertEqual(res.status, "fallback_ok")
        self.assertEqual(res.backend, "gh_api")
        self.assertEqual(res.items[0]["yaml"], sample_yaml)


class OmaExpansionAndLandscapeTests(unittest.TestCase):
    def test_oma_extra2_statements_oeis_summary_and_deduplication(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            oma_cache = root / "oma"
            (oma_cache / "data" / "sources").mkdir(parents=True)
            (oma_cache / "data" / "extra.json").write_text(json.dumps({"problems": []}), encoding="utf-8")
            (oma_cache / "data" / "sources" / "curated.json").write_text("[]", encoding="utf-8")
            (oma_cache / "data" / "sources" / "stackexchange.json").write_text(
                json.dumps(
                    [
                        {
                            "site": "mathoverflow",
                            "id": 21003,
                            "title": "Stale static MO duplicate",
                            "score": 500,
                            "accepted": False,
                            "tags": ["open-problems", "nt.number-theory"],
                            "link": "https://mathoverflow.net/questions/21003",
                        },
                        {
                            "site": "math",
                            "id": 948616,
                            "title": "Stale static Math.SE duplicate",
                            "score": 200,
                            "accepted": False,
                            "tags": ["open-problems", "number-theory"],
                            "link": "https://math.stackexchange.com/questions/948616",
                        },
                        {
                            "site": "math",
                            "id": 777777,
                            "title": "Unique Math.SE open question",
                            "score": 150,
                            "accepted": False,
                            "tags": ["open-problems", "functional-analysis"],
                            "link": "https://math.stackexchange.com/questions/777777",
                        },
                    ]
                ),
                encoding="utf-8",
            )
            (oma_cache / "data" / "status_overrides.json").write_text(json.dumps({"entries": []}), encoding="utf-8")
            (oma_cache / "data" / "statements.json").write_text(
                json.dumps(
                    {
                        "aist-latin-square-imbalance-1-mod-3": {"decl": "OMA.S_aist.main"},
                        "arxiv-2611.33116": {"decl": "OMA.S_arxiv.main"},
                    }
                ),
                encoding="utf-8",
            )
            (oma_cache / "data" / "placeholders.json").write_text(
                json.dumps({"BusyBeaver.BB_6": ["BusyBeaver.BB_6.answer"]}),
                encoding="utf-8",
            )
            (oma_cache / "data" / "elsewhere_cleared.json").write_text(
                json.dumps({"entries": {"itp-shannon-capacity-c7": {"reason": "Overturned"}}}),
                encoding="utf-8",
            )
            (oma_cache / "data" / "settled_elsewhere.json").write_text(
                json.dumps({"entries": {"itp-shannon-capacity-c7": {"reason": "False alarm"}}}),
                encoding="utf-8",
            )
            (oma_cache / "data" / "extra2.json").write_text(
                json.dumps(
                    {
                        "meta": {"counts": {"OEIS conjectures (not formalized)": 18441}},
                        "sources": [
                            "MathOverflow (not formalized)",
                            "Mathematics Stack Exchange (not formalized)",
                            "OEIS conjectures (not formalized)",
                            "Open problems in information theory (gokhanmergen)",
                            "Conjectures of Luc Gillibert",
                            "arXiv abstracts (not formalized)",
                            "Literature (not formalized)",
                            "Open problems of Krzysztof Burdzy",
                            "AI Science Tracker (Marcello Pichini)",
                        ],
                        "rows": [
                            ["mo-21003", "Polynomial bijection QxQ -> Q", 0, ["General Algebra"], "", "https://mathoverflow.net/questions/21003", [], 68, 70, ["nt.number-theory"], "", 0],
                            ["mse-948616", "Fermat variation", 1, ["Number Theory"], "", "https://math.stackexchange.com/questions/948616", [], 60, 63, ["number-theory"], "", 0],
                            ["oeis-a000001", "A000001 group number", 2, ["Number Theory"], "", "https://oeis.org/A000001", [], 75, 55, [], "", 0],
                            ["itp-shannon-capacity-c7", "Shannon capacity of C7", 3, ["Information & Communication"], "", "https://example.org/c7", [], 70, 86, [], "", 0],
                            ["gillibert-geodesic-deletion", "Geodesic deletion", 4, ["Combinatorics"], "", "https://example.org/gillibert", [], 22, 62, [], "", 0],
                            ["arxiv-2611.33116", "Brauer classes Langlands", 5, ["Group Theory"], "", "https://arxiv.org/abs/2611.33116", [], 32, 70, ["math.RT", "2026"], "", 0],
                            ["arxiv-2611.99999", "Duplicate of live arXiv", 5, ["Combinatorics"], "", "https://arxiv.org/abs/2611.99999", [], 32, 70, ["math.CO", "2026"], "", 0],
                            ["tarski-finite-basis-semigroups", "Tarski finite basis", 6, ["Logic & Foundations"], "", "https://doi.org/10.5281/zenodo.24567351", [], 80, 95, [], "", 0],
                            ["burdzy-exit-directions", "Brownian exit directions", 7, ["Probability"], "", "https://example.org/burdzy", [], 34, 80, [], "", 0],
                            ["aist-latin-square-imbalance-1-mod-3", "Latin square imbalance", 8, ["Combinatorics"], "", "https://arxiv.org/abs/2603.08322", [], 32, 70, [], "", 0],
                        ],
                    }
                ),
                encoding="utf-8",
            )

            out = root / "out"
            out.mkdir()
            live_arxiv = [
                {
                    "id": "arxiv-2611.99999",
                    "collection": build.ARXIV_COLLECTION,
                    "title": "Live OAI-PMH title wins dedupe",
                    "area": "math.CO",
                    "url": "https://arxiv.org/abs/2611.99999",
                    "source_registry": build.ARXIV_SOURCE_REGISTRY,
                }
            ]
            live_mo = [
                {
                    "id": "mo-21003",
                    "collection": build.LIVE_MO_COLLECTION,
                    "title": "Live MO title wins dedupe",
                    "area": "nt.number-theory",
                    "url": "https://mathoverflow.net/questions/21003",
                    "source_registry": build.LIVE_MO_SOURCE_REGISTRY,
                }
            ]
            external_rows, collections_list, metrics, kourovka = build.build_external_collections(
                out=out,
                oma_cache=oma_cache,
                fc_open_now=100,
                fc_flagged=0,
                sync=False,
                arxiv_entries=live_arxiv,
                live_mo_entries=live_mo,
                aimpl_entries=[
                    {
                        "id": "aimpl-hilbertschemes",
                        "collection": build.AIMPL_COLLECTION,
                        "title": "Components of Hilbert schemes",
                        "area": "Algebraic geometry",
                        "url": "http://aimpl.org/hilbertschemes/",
                        "source_registry": build.AIMPL_SOURCE_REGISTRY,
                    }
                ],
                kourovka_status={"version": "51", "updated": "2026-12-01"},
            )
            ext_by_id = {r["id"]: r for r in external_rows}
            # OEIS row is NOT materialized into external_rows.
            self.assertNotIn("oeis-a000001", ext_by_id)
            # All curated non-OEIS extra2 collections + AIMPL + Math.SE are present.
            self.assertIn("aist-latin-square-imbalance-1-mod-3", ext_by_id)
            self.assertIn("burdzy-exit-directions", ext_by_id)
            self.assertIn("tarski-finite-basis-semigroups", ext_by_id)
            self.assertIn("gillibert-geodesic-deletion", ext_by_id)
            self.assertIn("itp-shannon-capacity-c7", ext_by_id)
            self.assertIn("aimpl-hilbertschemes", ext_by_id)
            self.assertIn("mse-777777", ext_by_id)
            # elsewhere_cleared.json overturned itp-shannon-capacity-c7 so it stays unflagged.
            self.assertEqual(ext_by_id["itp-shannon-capacity-c7"]["oma_override"], "")
            # extra2 arXiv prefers math.RT tag over broader Group Theory field.
            self.assertEqual(ext_by_id["arxiv-2611.33116"]["area"], "math.RT")
            # Live OAI-PMH and live MO win deduplication over static dumps.
            self.assertEqual(ext_by_id["arxiv-2611.99999"]["title"], "Live OAI-PMH title wins dedupe")
            self.assertEqual(ext_by_id["mo-21003"]["title"], "Live MO title wins dedupe")
            # collections list includes the OEIS summary row.
            cols = {r["name"]: r for r in collections_list}
            self.assertIn(build.OMA_OEIS_COLLECTION, cols)
            self.assertEqual(cols[build.OMA_OEIS_COLLECTION]["open_count"], 1)
            # metrics & kourovka record statements, placeholders, cleared, OEIS, and Kourovka edition.
            self.assertEqual(metrics["oma_formalized_statements"], 2)
            self.assertEqual(metrics["external_targets_oma_formalized"], 2)
            self.assertEqual(metrics["oma_placeholders"], 1)
            self.assertEqual(metrics["oma_elsewhere_cleared"], 1)
            self.assertEqual(kourovka["version"], 51)

    def test_landscape_covers_all_30_fields_assigns_all_four_tiers_and_preserves_hexagon(self):
        problems_rows = [
            {
                "id": f"co-{i}",
                "title": f"C {i}",
                "field": "math.CO",
                "tier": "catalog",
                "status": "open",
                "verification": "none",
                "attention": "quiet",
                "origin": "oma",
                "boundary": "Open",
                "evidence": "",
                "evidence_date": "",
                "verified_at": "",
                "source_url": "",
                "drift": "unchecked",
                "drift_hits": "0",
                "drift_checked_at": "",
                "drift_note": "",
                "truth_mines_path": "",
            }
            for i in range(22)
        ] + [
            {"id": "aimpl-1", "title": "Hilbert schemes", "field": "math.AG", "tier": "catalog", "status": "open", "verification": "none", "attention": "quiet", "origin": "aimpl", "boundary": "AIMPL", "evidence": "", "evidence_date": "", "verified_at": "", "source_url": "", "drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": "", "truth_mines_path": ""},
            {"id": "arx-lo-1", "title": "Logic conj", "field": "math.LO", "tier": "catalog", "status": "open", "verification": "none", "attention": "quiet", "origin": "arxiv", "boundary": "arXiv", "evidence": "", "evidence_date": "", "verified_at": "", "source_url": "", "drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": "", "truth_mines_path": ""},
            {"id": "f1", "title": "Ramsey", "field": "math.CO", "tier": "landmark", "status": "open", "verification": "certificate", "attention": "active", "origin": "curated", "boundary": "R(5,5)", "evidence": "LP bound", "evidence_date": "2025-09-01", "verified_at": "2026-12-02", "source_url": "https://arxiv.org/abs/2409.15709", "drift": "moved", "drift_hits": "2", "drift_checked_at": "2026-12-02T00:00:00Z", "drift_note": "", "truth_mines_path": ""},
            {"id": "f2", "title": "Hadamard", "field": "math.CO", "tier": "landmark", "status": "bounded", "verification": "certificate", "attention": "active", "origin": "curated", "boundary": "2396", "evidence": "2026", "evidence_date": "2026-11-03", "verified_at": "2026-12-02", "source_url": "https://arxiv.org/abs/2610.27175", "drift": "current", "drift_hits": "0", "drift_checked_at": "2026-12-02T00:00:00Z", "drift_note": "", "truth_mines_path": ""},
            {"id": "f3", "title": "P vs NP", "field": "math.LO", "tier": "millennium", "status": "open", "verification": "none", "attention": "quiet", "origin": "curated", "boundary": "Open", "evidence": "Clay", "evidence_date": "2000-05-24", "verified_at": "2026-12-02", "source_url": "https://www.claymath.org/millennium/", "drift": "current", "drift_hits": "0", "drift_checked_at": "2026-12-02T00:00:00Z", "drift_note": "", "truth_mines_path": ""},
            {"id": "tm-co", "title": "Rado", "field": "math.CO", "tier": "catalog", "status": "settled", "verification": "lean", "attention": "ours", "origin": "truth_mines", "boundary": "Proved", "evidence": "", "evidence_date": "", "verified_at": "", "source_url": "", "drift": "current", "drift_hits": "0", "drift_checked_at": "", "drift_note": "", "truth_mines_path": "TruthMines/RadoBoundedness"},
            {"id": "tm-ac", "title": "Shears", "field": "math.AC", "tier": "catalog", "status": "settled", "verification": "lean", "attention": "ours", "origin": "truth_mines", "boundary": "Refuted", "evidence": "", "evidence_date": "", "verified_at": "", "source_url": "", "drift": "current", "drift_hits": "0", "drift_checked_at": "", "drift_note": "", "truth_mines_path": "TruthMines/QuadraticPermutationEquivalence"},
            {"id": "fc-mp", "title": "Quantum", "field": "math.MP", "tier": "catalog", "status": "open", "verification": "none", "attention": "quiet", "origin": "formal_conjectures", "boundary": "FC", "evidence": "", "evidence_date": "", "verified_at": "", "source_url": "", "drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": "", "truth_mines_path": ""},
            {"id": "fc-gr", "title": "Kourovka", "field": "math.GR", "tier": "catalog", "status": "open", "verification": "none", "attention": "quiet", "origin": "formal_conjectures", "boundary": "FC", "evidence": "", "evidence_date": "", "verified_at": "", "source_url": "", "drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": "", "truth_mines_path": ""},
        ]

        rows = landscape.build_landscape_rows(
            problems_rows,
            hexagon_counts={"math.CO": 40, "math.AG": 12},
        )
        self.assertEqual(len(rows), 30)
        by_code = {r["field_code"]: r for r in rows}
        self.assertEqual(set(by_code), set(venues.ALL_MATH_ARXIV_CATEGORIES))

        # High tier: >= 2 curated frontiers AND >= 20 external open problems.
        self.assertEqual(by_code["math.CO"]["coverage_tier"], "high")
        self.assertEqual(by_code["math.CO"]["curated_count"], 2)
        self.assertEqual(by_code["math.CO"]["curated_open"], 1)
        self.assertEqual(by_code["math.CO"]["curated_bounded"], 1)
        self.assertEqual(by_code["math.CO"]["drift_moved"], 1)
        self.assertEqual(by_code["math.CO"]["hexagon_works"], 40)
        self.assertEqual(by_code["math.CO"]["truth_mines_count"], 1)
        self.assertEqual(by_code["math.CO"]["truth_mines_settled"], 1)

        # Medium tier: >= 1 curated frontier (math.LO has 1 curated + 1 arXiv target).
        self.assertEqual(by_code["math.LO"]["coverage_tier"], "medium")
        self.assertEqual(by_code["math.LO"]["arxiv_recent"], 1)

        # Low tier: signal > 0, zero curated, < 10 external open (math.AG has 1 AIMPL + 12 Hexagon works).
        self.assertEqual(by_code["math.AG"]["coverage_tier"], "low")
        self.assertEqual(by_code["math.AG"]["aimpl_lists"], 1)
        self.assertEqual(by_code["math.AG"]["hexagon_works"], 12)
        self.assertEqual(by_code["math.MP"]["formal_conjectures_open"], 1)
        self.assertEqual(by_code["math.GR"]["formal_conjectures_open"], 1)
        self.assertEqual(by_code["math.AC"]["truth_mines_settled"], 1)

        # Blind spot: zero signals across every layer (e.g. math.SG).
        self.assertEqual(by_code["math.SG"]["coverage_tier"], "blind_spot")

        # Zero-network rebuild preserves prior hexagon_works counts.
        preserved = landscape.build_landscape_rows(
            problems_rows,
            hexagon_counts=None,
            previous_landscape_rows=rows,
        )
        self.assertEqual(preserved, rows)

        # Staging validation rejects invalid coverage_tier and wrong row count.
        with TemporaryDirectory() as tmp:
            staging = Path(tmp)
            import frontiers
            frontiers.write_problems_csv(staging / "problems.csv", problems_rows)
            landscape.write_landscape_csv(staging / "landscape.csv", rows)
            frontiers.write_json_atomic(
                staging / "meta.json",
                {
                    "collections": [],
                    "generated_at": "2026-12-02T00:00:00Z",
                    "mode": "ours-only",
                    "recall": {"caught": 1, "total": 1, "cases": []},
                    "sources": {"venue_health": {}, "venue_health_summary": {"ok": 0, "fallback": 0, "degraded": 0}},
                    "totals": {"problems": len(problems_rows)},
                },
            )
            atlas_file = staging / "atlas.html"
            atlas_file.write_text('<!DOCTYPE html><script id="atlas-data">{}</script>', encoding="utf-8")
            self.assertEqual(refresh.validate_staging(staging, "ours-only", atlas_path=atlas_file), [])

            bad_rows = [dict(r) for r in rows]
            bad_rows[0]["coverage_tier"] = "unknown"
            landscape.write_landscape_csv(staging / "landscape.csv", bad_rows)
            self.assertTrue(any("coverage_tier" in err for err in refresh.validate_staging(staging, "ours-only", atlas_path=atlas_file)))

            landscape.write_landscape_csv(staging / "landscape.csv", rows[:29])
            self.assertTrue(any("Expected 30" in err for err in refresh.validate_staging(staging, "ours-only", atlas_path=atlas_file)))

    def test_venue_health_normalization_reports_ok_fallback_and_degraded(self):
        raw = {
            "arxiv_recent": {"status": "fallback_ok", "backend": "datacite", "error": "OAI 503"},
            "aimpl": {"status": "ok", "backend": "aimpl_http", "error": ""},
            "drift_zenodo": {"status": "rate_limited", "backend": "zenodo", "error": "HTTP 429"},
        }
        normalized = {
            name: build.normalize_venue_health_entry(info, checked_at="2026-12-02")
            for name, info in raw.items()
        }
        summary = build.summarize_venue_health(normalized)
        self.assertEqual(summary, {"ok": 1, "fallback": 1, "degraded": 1})
        self.assertEqual(normalized["arxiv_recent"]["status"], "fallback")
        self.assertEqual(normalized["aimpl"]["status"], "ok")
        self.assertEqual(normalized["drift_zenodo"]["status"], "degraded")

    def test_fetch_formal_conjectures_open_prs_filters_noise_and_caches(self):
        pages = [
            {
                "data": {
                    "repository": {
                        "pullRequests": {
                            "pageInfo": {"hasNextPage": False, "endCursor": None},
                            "nodes": [
                                {
                                    "number": 8984,
                                    "title": "feat(ErdosProblems/530): formalize Erdős Problem 530 and link disproof of Part ii",
                                    "url": "https://github.com/google-deepmind/formal-conjectures/pull/8984",
                                    "updatedAt": "2026-12-02T10:00:00Z",
                                    "createdAt": "2026-12-01T08:00:00Z",
                                    "files": {"nodes": [{"path": "FormalConjectures/ErdosProblems/530.lean"}]},
                                },
                                {
                                    "number": 9180,
                                    "title": "ci: add Lemryn pull request report",
                                    "url": "https://github.com/google-deepmind/formal-conjectures/pull/9180",
                                    "updatedAt": "2026-12-03T01:00:00Z",
                                    "createdAt": "2026-12-03T01:00:00Z",
                                    "files": {"nodes": [{"path": ".github/workflows/lemryn.yml"}]},
                                },
                                {
                                    "number": 9999,
                                    "title": "feat: mass sweep touching 12 files",
                                    "url": "https://github.com/google-deepmind/formal-conjectures/pull/9999",
                                    "updatedAt": "2026-12-03T01:00:00Z",
                                    "createdAt": "2026-12-03T01:00:00Z",
                                    "files": {
                                        "nodes": [
                                            {"path": f"FormalConjectures/ErdosProblems/{i}.lean"}
                                            for i in range(12)
                                        ]
                                    },
                                },
                            ],
                        }
                    }
                }
            }
        ]
        calls = 0

        def fake_gh(cmd, **_kwargs):
            nonlocal calls
            calls += 1
            return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(pages[0]), stderr="")

        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            first = venues.fetch_formal_conjectures_open_prs(gh_runner=fake_gh, cache_dir=cache_dir)
            second = venues.fetch_formal_conjectures_open_prs(gh_runner=fake_gh, cache_dir=cache_dir)
            self.assertEqual(calls, 1)
            self.assertEqual(first.status, "ok")
            self.assertEqual(second.status, "ok")
            self.assertEqual(len(first.items), 1)
            self.assertEqual(first.items[0]["number"], 8984)
            self.assertEqual(first.items[0]["date"], "2026-12-02")
            self.assertEqual(first.items[0]["paths"], ["FormalConjectures/ErdosProblems/530.lean"])

    def test_fetch_formal_conjectures_open_prs_uses_env_token_and_paginates(self):
        def page(number, next_cursor):
            pull_requests = {
                "pageInfo": {"hasNextPage": next_cursor is not None, "endCursor": next_cursor},
                "nodes": [{
                    "number": number,
                    "title": f"Formalize Erdős Problem {number}",
                    "url": f"https://github.com/google-deepmind/formal-conjectures/pull/{number}",
                    "updatedAt": "2026-12-02T10:00:00Z",
                    "files": {"nodes": [{"path": f"FormalConjectures/ErdosProblems/{number}.lean"}]},
                }],
            }
            payload = {"data": {"repository": {"pullRequests": pull_requests}}}
            return BytesIO(json.dumps(payload).encode("utf-8"))

        for env_name in ("GITHUB_TOKEN", "GH_TOKEN"):
            with self.subTest(env_name=env_name):
                with (
                    mock.patch.dict("os.environ", {env_name: " example-token "}, clear=True),
                    mock.patch.object(venues.subprocess, "run") as gh,
                    mock.patch.object(
                        venues.urllib.request, "urlopen", side_effect=[page(530, "cursor-next"), page(531, None)]
                    ) as urlopen,
                ):
                    result = venues.fetch_formal_conjectures_open_prs(cache_dir=None, timeout=7)

                self.assertEqual(result.status, "ok", result.error)
                self.assertEqual(result.backend, "github_graphql")
                self.assertEqual([item["number"] for item in result.items], [530, 531])
                gh.assert_not_called()
                calls = urlopen.call_args_list
                self.assertEqual(len(calls), 2)
                for call, expected_cursor in zip(calls, (None, "cursor-next")):
                    request = call.args[0]
                    self.assertEqual(request.full_url, "https://api.github.com/graphql")
                    self.assertEqual(request.get_method(), "POST")
                    self.assertEqual(request.get_header("Authorization"), "Bearer example-token")
                    self.assertEqual(request.get_header("Accept"), "application/json")
                    self.assertEqual(request.get_header("Content-type"), "application/json")
                    self.assertTrue(request.get_header("User-agent"))
                    self.assertEqual(call.kwargs["timeout"], 7)
                    self.assertEqual(json.loads(request.data)["variables"]["cursor"], expected_cursor)

    def test_fetch_formal_conjectures_open_prs_reports_missing_gh_without_token(self):
        with (
            mock.patch.dict("os.environ", {}, clear=True),
            mock.patch.object(venues.subprocess, "run", side_effect=FileNotFoundError("gh")) as gh,
        ):
            result = venues.fetch_formal_conjectures_open_prs(cache_dir=None)

        self.assertEqual(result.status, "error")
        self.assertEqual(result.backend, "github_graphql")
        self.assertEqual(result.items, [])
        self.assertEqual(
            result.error,
            "formal-conjectures PR fetch error: gh CLI not installed and GITHUB_TOKEN/GH_TOKEN not set",
        )
        self.assertEqual(gh.call_args.args[0][:3], ["gh", "api", "graphql"])

    def test_query_matches_text_folds_diacritics_apostrophes_dashes_and_special_latin(self):
        self.assertTrue(
            venues.query_matches_text(
                '"Polya\'s conjecture" Neumann',
                "Pólya’s conjecture for Neumann eigenvalues of annuli",
            )
        )
        self.assertTrue(
            venues.query_matches_text(
                '"Wilf\'s conjecture"',
                "A Lean 4 proof of Wilf’s conjecture for embedding dimension four",
            )
        )
        self.assertTrue(
            venues.query_matches_text(
                '"Erdos-Straus" conjecture',
                "Verified bounds for the Erdős–Straus conjecture",
            )
        )
        self.assertTrue(
            venues.query_matches_text(
                '"Cerny" automata',
                "The Černý (1969) conjecture for synchronizing automata",
            )
        )
        self.assertTrue(
            venues.query_matches_text(
                '"Laba" Fuglede',
                "Following Izabella Łaba on 1D Fuglede sets",
            )
        )
        self.assertFalse(
            venues.query_matches_text(
                '"Polya\'s conjecture" Neumann',
                "Completely unrelated combinatorics note",
            )
        )

    def test_palomar_drift_matches_accented_entries_skips_withdrawn_and_self_repo_and_caches(self):
        calls = 0

        def fake_http(url, _headers, _timeout):
            nonlocal calls
            calls += 1
            self.assertIn("data.palomar-registry.org/api/v1/results", url)
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "entries": [
                            {
                                "id": "PALOMAR-2026-10-09-000003",
                                "version": 1,
                                "status": "registered",
                                "title": "Strict Dirichlet Pólya inequality on simply connected planar domains",
                                "abstract": "Lean 4 proof accompanying https://arxiv.org/abs/2610.13139.",
                                "published_at": "2026-10-09T06:00:00Z",
                                "source": {"repository": "QuanyuTang/polya-dirichlet-palomar"},
                                "formalization": {"theorem_names": ["PolyaDirichlet.strict_bound"]},
                            },
                            {
                                "id": "PALOMAR-2026-10-10-000001",
                                "version": 1,
                                "status": "withdrawn",
                                "title": "Withdrawn Pólya inequality note",
                                "abstract": "Dirichlet eigenvalues.",
                                "published_at": "2026-10-10T00:00:00Z",
                                "source": {"repository": "someone/withdrawn"},
                                "formalization": {"theorem_names": []},
                            },
                            {
                                "id": "PALOMAR-2026-12-01-000002",
                                "version": 1,
                                "status": "registered",
                                "title": "Strict Dirichlet Pólya inequality (self mirror)",
                                "abstract": "Internal mirror.",
                                "published_at": "2026-12-01T00:00:00Z",
                                "source": {"repository": "tomato414941/truth-mines"},
                                "formalization": {"theorem_names": []},
                            },
                            {
                                "id": "PALOMAR-2026-12-01-000099",
                                "version": 1,
                                "status": "registered",
                                "title": "Unrelated Graph Coloring Theorem",
                                "abstract": "No Laplacian eigenvalues.",
                                "published_at": "2026-12-01T00:00:00Z",
                                "source": {"repository": "someone/unrelated"},
                                "formalization": {"theorem_names": []},
                            },
                        ]
                    }
                ),
            )

        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            first = venues.fetch_palomar_drift(
                '"Polya inequality" Dirichlet',
                "2026-09-24",
                http_get=fake_http,
                cache_dir=cache_dir,
            )
            second = venues.fetch_palomar_drift(
                '"Polya inequality" Dirichlet',
                "2026-09-24",
                http_get=fake_http,
                cache_dir=cache_dir,
            )
            self.assertEqual(calls, 1)
            self.assertEqual(first.status, "ok")
            self.assertEqual(second.status, "ok")
            self.assertEqual(first.backend, "palomar")
            self.assertEqual(len(first.items), 1)
            item = first.items[0]
            self.assertEqual(item["url"], "https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000003&version=1")
            self.assertEqual(item["date"], "2026-10-09")
            self.assertIn("https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000003", item["extra_urls"])
            self.assertIn("https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-09-000003", item["extra_urls"])
            self.assertIn("https://github.com/QuanyuTang/polya-dirichlet-palomar", item["extra_urls"])
            self.assertIn("https://arxiv.org/abs/2610.13139", item["extra_urls"])

    def test_palomar_drift_feed_paginates_cursor_excludes_self_and_caches_nonempty_only(self):
        seen_cursors: list[str | None] = []

        def empty_http(_url, _headers, _timeout):
            return venues.HttpResponse(200, json.dumps({"entries": [], "next": None}))

        def paged_http(url, _headers, _timeout):
            params = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
            cursor = params.get("cursor", [None])[0]
            seen_cursors.append(cursor)
            if cursor is None:
                return venues.HttpResponse(
                    200,
                    json.dumps({
                        "entries": [
                            {
                                "id": "PALOMAR-2026-10-09-000003",
                                "version": 1,
                                "status": "registered",
                                "title": "Strict Dirichlet Pólya inequality on planar domains",
                                "abstract": "Lean 4 proof.",
                                "published_at": "2026-10-09T06:00:00Z",
                                "source": {"repository": "QuanyuTang/polya-dirichlet-palomar"},
                                "formalization": {"theorem_names": ["PolyaDirichlet.strict_bound"]},
                            },
                            {
                                "id": "PALOMAR-2026-12-01-000002",
                                "version": 1,
                                "status": "registered",
                                "title": "Strict Dirichlet Pólya inequality (self mirror)",
                                "abstract": "Internal mirror.",
                                "published_at": "2026-12-01T00:00:00Z",
                                "source": {"repository": "tomato414941/truth-mines"},
                                "formalization": {"theorem_names": []},
                            },
                        ],
                        "next": "page-2-cursor",
                    }),
                )
            return venues.HttpResponse(
                200,
                json.dumps({
                    "entries": [
                        {
                            "id": "PALOMAR-2026-10-10-000001",
                            "version": 1,
                            "status": "withdrawn",
                            "title": "Withdrawn Krzyz note",
                            "abstract": "Withdrawn.",
                            "published_at": "2026-10-10T00:00:00Z",
                            "source": {"repository": "someone/withdrawn"},
                            "formalization": {"theorem_names": []},
                        },
                        {
                            "id": "PALOMAR-2026-12-02-000007",
                            "version": 2,
                            "status": "registered",
                            "title": "Sharp coefficient bound",
                            "abstract": "Formalized in Lean 4.",
                            "published_at": "2026-12-02T09:00:00Z",
                            "source": {"repository": "alice/krzyz-lean"},
                            "formalization": {"theorem_names": ["KrzyzConjecture.degree_five"]},
                        },
                    ],
                    "next": None,
                }),
            )

        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            empty_res = venues.fetch_palomar_drift_feed(
                [("polya", '"Polya inequality"')],
                http_get=empty_http,
                cache_dir=cache_dir,
            )
            self.assertEqual(empty_res.status, "ok")
            self.assertTrue(empty_res.complete)
            self.assertEqual(empty_res.items, [])
            self.assertEqual(list(cache_dir.rglob("*.json")), [])

            first = venues.fetch_palomar_drift_feed(
                [("polya", '"Polya inequality" Dirichlet'), ("krzyz", '"KrzyzConjecture"')],
                http_get=paged_http,
                cache_dir=cache_dir,
            )
            self.assertEqual(seen_cursors, [None, "page-2-cursor"])
            self.assertEqual(first.status, "ok")
            self.assertTrue(first.complete)
            self.assertEqual(
                [(item["problem_id"], item["url"]) for item in first.items],
                [
                    ("polya", "https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000003&version=1"),
                    ("krzyz", "https://palomar-registry.org/entry?id=PALOMAR-2026-12-02-000007&version=2"),
                ],
            )

            cached = venues.fetch_palomar_drift_feed(
                [("krzyz-again", '"KrzyzConjecture"')],
                http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("cache should satisfy lookup")),
                cache_dir=cache_dir,
            )
            self.assertEqual(cached.status, "ok")
            self.assertTrue(cached.complete)
            self.assertEqual([item["problem_id"] for item in cached.items], ["krzyz-again"])

    def test_datacite_query_expands_diacritic_names_in_or_groups(self):
        seen_urls: list[str] = []

        def fake_http(url, _headers, _timeout):
            seen_urls.append(url)
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "data": [
                            {
                                "id": "10.48550/arxiv.2610.19455",
                                "attributes": {
                                    "created": "2026-10-15T02:38:58Z",
                                    "titles": [
                                        {
                                            "title": "New Qualitative and Quantitative Estimates for Neumann Eigenvalues toward Pólya's Conjecture"
                                        }
                                    ],
                                    "descriptions": [
                                        {
                                            "description": "We introduce the Enhanced Neumann Pólya inequality."
                                        }
                                    ],
                                },
                            }
                        ]
                    }
                ),
            )

        res = venues.fetch_arxiv_drift(
            '"Polya\'s conjecture" Neumann',
            "2026-09-24",
            http_get=fake_http,
        )
        self.assertEqual(res.status, "ok")
        self.assertEqual(len(res.items), 1)
        self.assertEqual(res.items[0]["url"], "https://arxiv.org/abs/2610.19455")
        self.assertEqual(len(seen_urls), 1)
        qs = urllib.parse.parse_qs(urllib.parse.urlparse(seen_urls[0]).query)
        self.assertIn("pólya's conjecture", qs["query"][0])
        self.assertIn("polya's conjecture", qs["query"][0])
        self.assertIn(" OR ", qs["query"][0])


class GitHubRepoDriftFeedTests(unittest.TestCase):
    def test_parse_github_repo_search_items_filters_forks_archived_self_repos_and_normalizes(self):
        payload = {
            "items": [
                {
                    "full_name": "nil-commits/hypercube-c6-turan-lean4",
                    "name": "hypercube-c6-turan-lean4",
                    "html_url": "https://github.com/nil-commits/hypercube-c6-turan-lean4",
                    "description": "Lean 4 verification of hypercube C6 Turan density bounds",
                    "topics": ["lean4", "combinatorics", ""],
                    "pushed_at": "2026-12-03T18:45:00Z",
                    "updated_at": "2026-12-01T00:00:00Z",
                    "stargazers_count": 42,
                    "fork": False,
                    "archived": False,
                },
                {
                    "full_name": "NIL-COMMITS/HYPERCUBE-C6-TURAN-LEAN4",
                    "name": "hypercube-c6-turan-lean4",
                    "html_url": "https://github.com/nil-commits/hypercube-c6-turan-lean4",
                    "description": "Duplicate case variation",
                    "pushed_at": "2026-12-02T00:00:00Z",
                    "stargazers_count": 10,
                    "fork": False,
                    "archived": False,
                },
                {
                    "full_name": "alice/updated-fallback-repo",
                    "name": "updated-fallback-repo",
                    "html_url": "https://github.com/alice/updated-fallback-repo",
                    "description": None,
                    "topics": None,
                    "pushed_at": None,
                    "updated_at": "2026-11-29T09:30:00Z",
                    "stargazers_count": None,
                    "fork": False,
                    "archived": False,
                },
                {
                    "full_name": "bob/forked-lean-proof",
                    "name": "forked-lean-proof",
                    "html_url": "https://github.com/bob/forked-lean-proof",
                    "description": "Fork should be skipped",
                    "pushed_at": "2026-12-03T00:00:00Z",
                    "fork": True,
                    "archived": False,
                },
                {
                    "full_name": "carol/archived-lean-proof",
                    "name": "archived-lean-proof",
                    "html_url": "https://github.com/carol/archived-lean-proof",
                    "description": "Archived should be skipped",
                    "pushed_at": "2026-12-03T00:00:00Z",
                    "fork": False,
                    "archived": True,
                },
                {
                    "full_name": "tomato414941/truth-mines",
                    "name": "truth-mines",
                    "html_url": "https://github.com/tomato414941/truth-mines",
                    "description": "Self repo must be skipped",
                    "pushed_at": "2026-12-04T00:00:00Z",
                    "fork": False,
                    "archived": False,
                },
                {
                    "full_name": "Tomato414941/truth-mines-mirror",
                    "name": "truth-mines-mirror",
                    "html_url": "https://github.com/Tomato414941/truth-mines-mirror",
                    "description": "Self prefix repo must be skipped",
                    "pushed_at": "2026-12-04T00:00:00Z",
                    "fork": False,
                    "archived": False,
                },
                {
                    "full_name": "truth-mines/lean-formalizations",
                    "name": "lean-formalizations",
                    "html_url": "https://github.com/truth-mines/lean-formalizations",
                    "description": "Self org repo must be skipped",
                    "pushed_at": "2026-12-04T00:00:00Z",
                    "fork": False,
                    "archived": False,
                },
            ]
        }
        parsed = venues.parse_github_repo_search_items(payload)
        self.assertEqual(
            parsed,
            [
                {
                    "full_name": "nil-commits/hypercube-c6-turan-lean4",
                    "name": "hypercube-c6-turan-lean4",
                    "url": "https://github.com/nil-commits/hypercube-c6-turan-lean4",
                    "description": "Lean 4 verification of hypercube C6 Turan density bounds",
                    "topics": ["lean4", "combinatorics"],
                    "date": "2026-12-03",
                    "stars": 42,
                },
                {
                    "full_name": "alice/updated-fallback-repo",
                    "name": "updated-fallback-repo",
                    "url": "https://github.com/alice/updated-fallback-repo",
                    "description": "",
                    "topics": [],
                    "date": "2026-11-29",
                    "stars": 0,
                },
            ],
        )

    def test_github_repo_drift_feed_matches_name_description_topics_paginates_and_dedupes(self):
        queries = [
            ("szekeres", '"Szekeres conjecture"'),
            ("szekeres", '"Szekeres" lean4'),
            ("wilf", '"Wilf\'s conjecture"'),
            ("polya", '"Polya inequality"'),
        ]
        seen_calls: list[tuple[str, str]] = []

        def fake_http(url, _headers, _timeout):
            params = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
            q_val = params["q"][0]
            page_val = params["page"][0]
            self.assertIn("pushed:>=2026-11-05", q_val)
            self.assertEqual(params["sort"], ["updated"])
            self.assertEqual(params["order"], ["desc"])
            seen_calls.append((q_val, page_val))
            if q_val.startswith("topic:lean4") and page_val == "1":
                return venues.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "total_count": 3,
                            "items": [
                                {
                                    "full_name": "alice/szekeres-conjecture-lean4",
                                    "name": "szekeres-conjecture-lean4",
                                    "html_url": "https://github.com/alice/szekeres-conjecture-lean4",
                                    "description": "",
                                    "topics": ["lean4"],
                                    "pushed_at": "2026-12-02T10:00:00Z",
                                    "stargazers_count": 7,
                                    "fork": False,
                                    "archived": False,
                                },
                                {
                                    "full_name": "bob/semigroup-proofs",
                                    "name": "semigroup-proofs",
                                    "html_url": "https://github.com/bob/semigroup-proofs",
                                    "description": "A Lean 4 proof of Wilf’s conjecture for embedding dimension four",
                                    "topics": ["lean4", "mathlib"],
                                    "pushed_at": "2026-12-03T12:00:00Z",
                                    "stargazers_count": 15,
                                    "fork": False,
                                    "archived": False,
                                },
                            ],
                        }
                    ),
                )
            if q_val.startswith("topic:lean4") and page_val == "2":
                return venues.HttpResponse(
                    200,
                    json.dumps(
                        {
                            "total_count": 3,
                            "items": [
                                {
                                    "full_name": "carol/spectral-domains",
                                    "name": "spectral-domains",
                                    "html_url": "https://github.com/carol/spectral-domains",
                                    "description": "Laplacian eigenvalue estimates",
                                    "topics": ["lean4", "polya-inequality"],
                                    "pushed_at": "2026-12-01T08:00:00Z",
                                    "stargazers_count": 5,
                                    "fork": False,
                                    "archived": False,
                                }
                            ],
                        }
                    ),
                )
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "total_count": 2,
                        "items": [
                            {
                                "full_name": "alice/szekeres-conjecture-lean4",
                                "name": "szekeres-conjecture-lean4",
                                "html_url": "https://github.com/alice/szekeres-conjecture-lean4",
                                "description": "",
                                "topics": ["lean4"],
                                "pushed_at": "2026-12-02T10:00:00Z",
                                "stargazers_count": 7,
                                "fork": False,
                                "archived": False,
                            },
                            {
                                "full_name": "dave/unrelated-json-tools",
                                "name": "unrelated-json-tools",
                                "html_url": "https://github.com/dave/unrelated-json-tools",
                                "description": "JSON utilities",
                                "topics": ["lean4"],
                                "pushed_at": "2026-12-03T00:00:00Z",
                                "stargazers_count": 1,
                                "fork": False,
                                "archived": False,
                            },
                        ],
                    }
                ),
            )

        res = venues.fetch_github_repo_drift_feed(
            queries,
            since_date="2026-11-05",
            search_queries=("topic:lean4", "proof mathlib in:name,description"),
            http_get=fake_http,
            max_pages=2,
            per_page=2,
        )
        self.assertEqual(res.status, "ok")
        self.assertEqual(res.backend, "github_search")
        self.assertTrue(res.complete)
        self.assertTrue(res.fetched_at)
        self.assertEqual(len(seen_calls), 3)
        self.assertEqual(
            [(item["problem_id"], item["venue"], item["title"], item["url"], item["date"]) for item in res.items],
            [
                (
                    "szekeres",
                    "github_repo",
                    "alice/szekeres-conjecture-lean4",
                    "https://github.com/alice/szekeres-conjecture-lean4",
                    "2026-12-02",
                ),
                (
                    "wilf",
                    "github_repo",
                    "bob/semigroup-proofs: A Lean 4 proof of Wilf’s conjecture for embedding dimension four",
                    "https://github.com/bob/semigroup-proofs",
                    "2026-12-03",
                ),
                (
                    "polya",
                    "github_repo",
                    "carol/spectral-domains: Laplacian eigenvalue estimates",
                    "https://github.com/carol/spectral-domains",
                    "2026-12-01",
                ),
            ],
        )
        self.assertTrue(all(item["checked_at"] == res.fetched_at for item in res.items))

    def test_github_repo_drift_feed_caches_24h_and_retries_empty_catalog(self):
        repo_payload = {
            "total_count": 1,
            "items": [
                {
                    "full_name": "alice/cerny-automata-lean4",
                    "name": "cerny-automata-lean4",
                    "html_url": "https://github.com/alice/cerny-automata-lean4",
                    "description": "Formal verification of Černý conjecture bounds",
                    "topics": ["lean4", "automata"],
                    "pushed_at": "2026-12-03T04:00:00Z",
                    "stargazers_count": 12,
                    "fork": False,
                    "archived": False,
                }
            ],
        }
        calls = 0

        def empty_http(_url, _headers, _timeout):
            nonlocal calls
            calls += 1
            return venues.HttpResponse(200, json.dumps({"total_count": 0, "items": []}))

        def populated_http(_url, _headers, _timeout):
            nonlocal calls
            calls += 1
            return venues.HttpResponse(200, json.dumps(repo_payload))

        with TemporaryDirectory() as tmp:
            cache = Path(tmp)
            first_empty = venues.fetch_github_repo_drift_feed(
                [("cerny", '"Cerny conjecture"')],
                since_date="2026-11-05",
                search_queries=("topic:lean4",),
                http_get=empty_http,
                cache_dir=cache,
                max_pages=1,
            )
            self.assertEqual(first_empty.status, "ok")
            self.assertTrue(first_empty.complete)
            self.assertEqual(first_empty.items, [])
            self.assertEqual(list(cache.rglob("*.json")), [])

            key = "github_repo_drift:2026-11-05:1:100:topic:lean4"
            venues.write_venue_cache(
                cache,
                "github_repo_drift",
                key,
                {"status": "ok", "backend": "github_search", "repos": [], "error": "", "complete": True},
            )
            populated = venues.fetch_github_repo_drift_feed(
                [("cerny", '"Cerny conjecture"')],
                since_date="2026-11-05",
                search_queries=("topic:lean4",),
                http_get=populated_http,
                cache_dir=cache,
                max_pages=1,
            )
            self.assertEqual(calls, 2)
            self.assertEqual(len(populated.items), 1)
            self.assertEqual(populated.items[0]["problem_id"], "cerny")

            from_cache = venues.fetch_github_repo_drift_feed(
                [("automata-q", "automata lean4")],
                since_date="2026-11-05",
                search_queries=("topic:lean4",),
                http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("cache should satisfy lookup")),
                cache_dir=cache,
                max_pages=1,
            )
            self.assertEqual(from_cache.status, "ok")
            self.assertTrue(from_cache.complete)
            self.assertEqual(from_cache.fetched_at, populated.fetched_at)
            self.assertEqual([item["problem_id"] for item in from_cache.items], ["automata-q"])

    def test_github_repo_drift_feed_uses_env_token_or_gh_cli_fallback(self):
        sample_payload = {
            "total_count": 1,
            "items": [
                {
                    "full_name": "math/hadamard-2396-lean",
                    "name": "hadamard-2396-lean",
                    "html_url": "https://github.com/math/hadamard-2396-lean",
                    "description": "Lean 4 certificate for Hadamard matrix order 2396",
                    "topics": ["lean4"],
                    "pushed_at": "2026-12-03T01:00:00Z",
                    "stargazers_count": 9,
                    "fork": False,
                    "archived": False,
                }
            ],
        }
        for env_name in ("GITHUB_TOKEN", "GH_TOKEN"):
            with self.subTest(env_name=env_name):
                with (
                    mock.patch.dict("os.environ", {env_name: " example-gh-token "}, clear=True),
                    mock.patch.object(venues.subprocess, "run") as gh,
                    mock.patch.object(
                        venues.urllib.request,
                        "urlopen",
                        return_value=BytesIO(json.dumps(sample_payload).encode("utf-8")),
                    ) as urlopen,
                ):
                    res = venues.fetch_github_repo_drift_feed(
                        [("hadamard", '"Hadamard matrix" 2396')],
                        since_date="2026-11-05",
                        search_queries=("topic:lean4",),
                        cache_dir=None,
                        timeout=9,
                    )
                self.assertEqual(res.status, "ok", res.error)
                self.assertTrue(res.complete)
                self.assertEqual([item["problem_id"] for item in res.items], ["hadamard"])
                gh.assert_not_called()
                req = urlopen.call_args.args[0]
                self.assertTrue(req.full_url.startswith("https://api.github.com/search/repositories?"))
                self.assertEqual(req.get_header("Authorization"), "Bearer example-gh-token")
                self.assertEqual(req.get_header("Accept"), "application/vnd.github+json")
                self.assertEqual(urlopen.call_args.kwargs["timeout"], 9)

        gh_cmds: list[list[str]] = []

        def fake_gh(cmd, **_kwargs):
            gh_cmds.append(list(cmd))
            return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(sample_payload), stderr="")

        with mock.patch.dict("os.environ", {}, clear=True):
            gh_res = venues.fetch_github_repo_drift_feed(
                [("hadamard", '"Hadamard matrix" 2396')],
                since_date="2026-11-05",
                search_queries=("topic:lean4",),
                gh_runner=fake_gh,
                cache_dir=None,
            )
        self.assertEqual(gh_res.status, "ok")
        self.assertTrue(gh_res.complete)
        self.assertEqual(len(gh_cmds), 1)
        self.assertEqual(gh_cmds[0][:2], ["gh", "api"])
        self.assertTrue(gh_cmds[0][2].startswith("search/repositories?"))
        self.assertEqual([item["problem_id"] for item in gh_res.items], ["hadamard"])

        with (
            mock.patch.dict("os.environ", {}, clear=True),
            mock.patch.object(venues.subprocess, "run", side_effect=FileNotFoundError("gh")),
        ):
            missing_gh = venues.fetch_github_repo_drift_feed(
                [("hadamard", '"Hadamard matrix" 2396')],
                since_date="2026-11-05",
                search_queries=("topic:lean4",),
                cache_dir=None,
            )
        self.assertEqual(missing_gh.status, "error")
        self.assertFalse(missing_gh.complete)
        self.assertIn("gh CLI not installed", missing_gh.error)

    def test_github_repo_drift_feed_redacts_token_and_handles_403_and_429_gracefully(self):
        secret = "example-secret-token"

        def failing_http(_url, headers, _timeout):
            self.assertEqual(headers.get("Authorization"), f"Bearer {secret}")
            raise RuntimeError(f"upstream failed with token {secret}")

        redacted = venues.fetch_github_repo_drift_feed(
            [("hadamard", '"Hadamard matrix"')],
            since_date="2026-11-05",
            search_queries=("topic:lean4",),
            http_get=failing_http,
            token=secret,
        )
        self.assertEqual(redacted.status, "error")
        self.assertFalse(redacted.complete)
        self.assertNotIn(secret, redacted.error)
        self.assertIn("[redacted]", redacted.error)

        first_hit_payload = {
            "total_count": 1,
            "items": [
                {
                    "full_name": "alice/rado-boundedness-lean",
                    "name": "rado-boundedness-lean",
                    "html_url": "https://github.com/alice/rado-boundedness-lean",
                    "description": "Rado boundedness conjecture proof",
                    "topics": ["lean4"],
                    "pushed_at": "2026-12-03T00:00:00Z",
                    "stargazers_count": 4,
                    "fork": False,
                    "archived": False,
                }
            ],
        }
        cases = (
            (venues.HttpResponse(429, "Too Many Requests"), "rate_limited", "429"),
            (
                venues.HttpResponse(
                    403,
                    '{"message": "API rate limit exceeded"}',
                    {"X-RateLimit-Remaining": "0"},
                ),
                "rate_limited",
                "403",
            ),
            (venues.HttpResponse(403, "Forbidden"), "error", "403"),
        )
        for second_resp, expected_status, expected_code in cases:
            with self.subTest(expected_status=expected_status, expected_code=expected_code):
                call_num = 0

                def flaky_http(_url, _headers, _timeout):
                    nonlocal call_num
                    call_num += 1
                    if call_num == 1:
                        return venues.HttpResponse(200, json.dumps(first_hit_payload))
                    return second_resp

                partial = venues.fetch_github_repo_drift_feed(
                    [("rado", '"Rado boundedness"')],
                    since_date="2026-11-05",
                    search_queries=("topic:lean4", "proof mathlib in:name,description"),
                    http_get=flaky_http,
                    max_pages=1,
                )
                self.assertEqual(partial.status, expected_status)
                self.assertEqual(partial.backend, "github_search")
                self.assertFalse(partial.complete)
                self.assertIn(expected_code, partial.error)
                self.assertEqual([item["problem_id"] for item in partial.items], ["rado"])

        def gh_rate_limited(cmd, **_kwargs):
            raise subprocess.CalledProcessError(
                1, cmd, stderr=f"HTTP 429: API rate limit exceeded for {secret}"
            )

        gh_err = venues.fetch_github_repo_drift_feed(
            [("rado", '"Rado boundedness"')],
            since_date="2026-11-05",
            search_queries=("topic:lean4",),
            gh_runner=gh_rate_limited,
            token=secret,
        )
        self.assertEqual(gh_err.status, "rate_limited")
        self.assertFalse(gh_err.complete)
        self.assertNotIn(secret, gh_err.error)
        self.assertIn("[redacted]", gh_err.error)

    def test_github_repo_drift_feed_defaults_since_date_and_bounds_request_budget(self):
        empty_res = venues.fetch_github_repo_drift_feed(
            [],
            http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("empty queries must not hit network")),
        )
        self.assertEqual(empty_res.status, "ok")
        self.assertTrue(empty_res.complete)
        self.assertEqual(empty_res.items, [])

        expected_since = (
            datetime.datetime.now(datetime.timezone.utc)
            - datetime.timedelta(days=venues.GITHUB_REPO_DRIFT_WINDOW_DAYS)
        ).date().isoformat()
        seen_queries: list[str] = []

        def full_page_http(url, _headers, _timeout):
            q_val = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)["q"][0]
            seen_queries.append(q_val)
            self.assertIn(f"pushed:>={expected_since}", q_val)
            return venues.HttpResponse(
                200,
                json.dumps(
                    {
                        "total_count": 500,
                        "items": [
                            {
                                "full_name": f"user/repo-{len(seen_queries)}",
                                "name": f"repo-{len(seen_queries)}",
                                "html_url": f"https://github.com/user/repo-{len(seen_queries)}",
                                "description": "Unrelated repository",
                                "topics": ["lean4"],
                                "pushed_at": "2026-12-03T00:00:00Z",
                                "stargazers_count": 1,
                                "fork": False,
                                "archived": False,
                            }
                        ],
                    }
                ),
            )

        res = venues.fetch_github_repo_drift_feed(
            [("demo", '"Nonexistent Conjecture"')],
            http_get=full_page_http,
            max_pages=2,
            per_page=1,
        )
        self.assertEqual(res.status, "ok")
        self.assertTrue(res.complete)
        self.assertEqual(len(seen_queries), len(venues.DEFAULT_GITHUB_REPO_DRIFT_QUERIES) * 2)
        self.assertLessEqual(len(seen_queries), 16)
        self.assertIn("user:ObuchiYuki language:Lean", venues.DEFAULT_GITHUB_REPO_DRIFT_QUERIES)
        self.assertIn("user:mathdiscoveries language:Lean", venues.DEFAULT_GITHUB_REPO_DRIFT_QUERIES)
        self.assertTrue(
            any("language:Lean" in q and "counterexample" in q for q in venues.DEFAULT_GITHUB_REPO_DRIFT_QUERIES)
        )
        self.assertTrue(
            any("language:Lean" in q and "open problem" in q for q in venues.DEFAULT_GITHUB_REPO_DRIFT_QUERIES)
        )


class LiveMinersDriftFeedTests(unittest.TestCase):
    def test_parse_isitsolved_status_md_keeps_active_statuses_and_skips_open_and_partial(self):
        status_md = (
            "# Is it solved? · status\n\n"
            "| Problem | Solved? | Status | Checked |\n"
            "|---|---|---|---|\n"
            "| [VP versus VNP (Valiant's conjecture)](https://isitsolved.com/vp-vs-vnp) | CLAIMED | claimed | 2026-12-02 |\n"
            "| [The Jacobian conjecture](/jacobian-conjecture) | YES | disproved | 2026-11-24 |\n"
            "| [Goldbach's conjecture](https://isitsolved.com/goldbach) | NO | open | 2026-12-01 |\n"
            "| [Yang–Mills existence and mass gap](https://isitsolved.com/yang-mills) | NO | partial | 2026-11-24 |\n"
            "| [The abc conjecture](https://isitsolved.com/abc) | DISPUTED | disputed | 2026-11-25 |\n"
        )
        entries = venues.parse_isitsolved_status_md(status_md)
        self.assertEqual(
            [(e["source"], e["url"], e["date"]) for e in entries],
            [
                ("isitsolved.com", "https://isitsolved.com/vp-vs-vnp", "2026-12-02"),
                ("isitsolved.com", "https://isitsolved.com/jacobian-conjecture", "2026-11-24"),
                ("isitsolved.com", "https://isitsolved.com/abc", "2026-11-25"),
            ],
        )
        self.assertIn("claimed", entries[0]["title"])
        self.assertIn("VP versus VNP", entries[0]["title"])

    def test_parse_live_miner_index_handles_tables_html_paragraphs_dates_and_excludes_self(self):
        self.assertEqual(
            venues.parse_live_miner_index("# Self\n- Some proof\n", "tomato414941/truth-mines"),
            [],
        )
        md = (
            "# Demo Miner\n\n"
            "| # | Target | Conjecture | Verdict |\n"
            "|---|---|---|---|\n"
            "| 1 | [`ferrero-conj`](targets/ferrero/COUNTEREXAMPLE.md) | Ferrero–Hall Conjecture 1.8 (2026-12-01) | **False** (`Lean 4`) |\n\n"
            '<table><tr><td><a href="solves/stanley/paper.pdf"><img src="assets/c.png"></a><br>'
            "<strong>Regular Stanley sequence</strong><br>Proof</td></tr></table>\n\n"
            "This repo holds [`von_neumann`](von_neumann): Solutions on von\n"
            "Neumann Poker with [elan](https://github.com/leanprover/elan).\n\n"
            "Install [elan](https://github.com/leanprover/elan) for Lean proofs.\n"
        )
        entries = venues.parse_live_miner_index(md, "alice/demo-miner", "README.md")
        by_url = {e["url"]: e for e in entries}
        self.assertIn("https://github.com/alice/demo-miner/blob/main/targets/ferrero/COUNTEREXAMPLE.md", by_url)
        self.assertEqual(
            by_url["https://github.com/alice/demo-miner/blob/main/targets/ferrero/COUNTEREXAMPLE.md"]["date"],
            "2026-12-01",
        )
        self.assertIn("https://github.com/alice/demo-miner/blob/main/solves/stanley/paper.pdf", by_url)
        self.assertEqual(
            by_url["https://github.com/alice/demo-miner/blob/main/solves/stanley/paper.pdf"]["title"],
            "alice/demo-miner: Regular Stanley sequence",
        )
        self.assertIn("https://github.com/alice/demo-miner/tree/main/von_neumann", by_url)
        self.assertIn(
            "von Neumann Poker",
            by_url["https://github.com/alice/demo-miner/tree/main/von_neumann"]["text"],
        )
        self.assertFalse(any("leanprover/elan" in e["url"] for e in entries))

    def test_live_miners_drift_feed_fetches_once_matches_strictly_and_caches_2h(self):
        empty = venues.fetch_live_miners_drift_feed(
            [],
            http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("empty queries must not hit network")),
        )
        self.assertEqual(empty.status, "ok")
        self.assertTrue(empty.complete)
        self.assertEqual(empty.items, [])

        calls: list[str] = []
        status_body = (
            "| Problem | Solved? | Status | Checked |\n"
            "|---|---|---|---|\n"
            "| [VP versus VNP (Valiant's conjecture)](https://isitsolved.com/vp-vs-vnp) | CLAIMED | claimed | 2026-12-02 |\n"
            "| [Goldbach's conjecture](https://isitsolved.com/goldbach) | NO | open | 2026-12-01 |\n"
        )
        miner_a_body = (
            "| # | Target | Conjecture |\n"
            "|---|---|---|\n"
            "| 1 | [`ferrero`](targets/ferrero/COUNTEREXAMPLE.md) | Ferrero–Hall Conjecture 1.8 (2026-12-03) |\n"
            "| 2 | [`row-a`](targets/a/PROOF.md) | Alpha property |\n"
            "| 3 | [`row-b`](targets/b/PROOF.md) | Beta property |\n"
        )
        miner_b_body = (
            "| Family | Subject |\n"
            "|---|---|\n"
            "| 287 | [Isomorphism of free group factors](reasoning_traces/free-group-factor-isomorphism.pdf) |\n"
        )

        def fake_http(url, _headers, _timeout):
            calls.append(url)
            if url == venues.ISITSOLVED_STATUS_URL:
                return venues.HttpResponse(200, status_body)
            if "alice/miner-a/main/README.md" in url:
                return venues.HttpResponse(200, miner_a_body)
            if "bob/miner-b/main/README.md" in url:
                return venues.HttpResponse(200, miner_b_body)
            return venues.HttpResponse(404, "")

        watched = (("alice/miner-a", "README.md"), ("bob/miner-b", "README.md"))
        queries = [
            ("vp-vs-vnp", '"VP versus VNP"'),
            ("vp-vs-vnp", '"Valiant\'s conjecture"'),
            ("goldbach", '"Goldbach\'s conjecture"'),
            ("ferrero", '"Ferrero-Hall"'),
            ("free-group", '"free group factors" isomorphism'),
            ("cross-row-nope", '"Alpha" "Beta"'),
        ]

        with TemporaryDirectory() as tmp:
            cache = Path(tmp)
            first = venues.fetch_live_miners_drift_feed(
                queries,
                http_get=fake_http,
                cache_dir=cache,
                watched_repos=watched,
            )
            self.assertEqual(first.status, "ok")
            self.assertEqual(first.backend, "live_miners")
            self.assertTrue(first.complete)
            self.assertEqual(len(calls), 3)
            by_pid = {item["problem_id"]: item for item in first.items}
            self.assertEqual(set(by_pid), {"vp-vs-vnp", "ferrero", "free-group"})
            self.assertEqual(sum(1 for item in first.items if item["problem_id"] == "vp-vs-vnp"), 1)
            self.assertEqual(by_pid["vp-vs-vnp"]["date"], "2026-12-02")
            self.assertEqual(by_pid["ferrero"]["date"], "2026-12-03")
            self.assertEqual(by_pid["free-group"]["date"], first.fetched_at[:10])
            self.assertEqual(
                by_pid["free-group"]["url"],
                "https://github.com/bob/miner-b/blob/main/reasoning_traces/free-group-factor-isomorphism.pdf",
            )

            cached = venues.fetch_live_miners_drift_feed(
                [("free-group-2", '"free group factors"')],
                http_get=lambda *_args: (_ for _ in ()).throw(AssertionError("cache should satisfy lookup")),
                cache_dir=cache,
                watched_repos=watched,
            )
            self.assertEqual(cached.status, "ok")
            self.assertTrue(cached.complete)
            self.assertEqual(cached.fetched_at, first.fetched_at)
            self.assertEqual([item["problem_id"] for item in cached.items], ["free-group-2"])

            for cache_file in (cache / "live_miners_drift").glob("*.json"):
                obj = json.loads(cache_file.read_text(encoding="utf-8"))
                obj["fetched_at"] = time.time() - venues.CACHE_TTL_2H - 30
                cache_file.write_text(json.dumps(obj), encoding="utf-8")
            calls.clear()
            refetched = venues.fetch_live_miners_drift_feed(
                [("ferrero", '"Ferrero-Hall"')],
                http_get=fake_http,
                cache_dir=cache,
                watched_repos=watched,
            )
            self.assertEqual(refetched.status, "ok")
            self.assertEqual(len(calls), 3)

    def test_live_miners_drift_feed_preserves_healthy_hits_on_partial_failure_without_caching(self):
        status_body = (
            "| Problem | Solved? | Status | Checked |\n"
            "|---|---|---|---|\n"
            "| [VP versus VNP](https://isitsolved.com/vp-vs-vnp) | CLAIMED | claimed | 2026-12-02 |\n"
        )

        for label, bad_status, expected_status in (
            ("http_404", 404, "error"),
            ("http_429", 429, "rate_limited"),
        ):
            with self.subTest(case=label):
                def flaky_http(url, _headers, _timeout):
                    if url == venues.ISITSOLVED_STATUS_URL:
                        return venues.HttpResponse(200, status_body)
                    if "alice/down/main/README.md" in url:
                        return venues.HttpResponse(bad_status, "unavailable")
                    return venues.HttpResponse(
                        200,
                        "| 1 | [`ok`](targets/ok/PROOF.md) | Surviving Proof Conjecture (2026-12-04) |\n",
                    )

                with TemporaryDirectory() as tmp:
                    cache = Path(tmp)
                    res = venues.fetch_live_miners_drift_feed(
                        [("vp", '"VP versus VNP"'), ("surviving", '"Surviving Proof Conjecture"')],
                        http_get=flaky_http,
                        cache_dir=cache,
                        watched_repos=(("alice/down", "README.md"), ("bob/up", "README.md")),
                    )
                    self.assertEqual(res.status, expected_status)
                    self.assertFalse(res.complete)
                    self.assertIn(str(bad_status), res.error)
                    self.assertEqual({item["problem_id"] for item in res.items}, {"vp", "surviving"})
                    self.assertEqual(list(cache.rglob("*.json")), [])

    def test_watched_miner_repos_aligned_with_prior_art_and_handles_nested_and_custom_index_paths(self):
        import importlib.util
        import sys

        prior_art_path = Path(__file__).resolve().parent.parent / "tools" / "check_prior_art.py"
        spec = importlib.util.spec_from_file_location("_test_check_prior_art_sync", prior_art_path)
        assert spec is not None and spec.loader is not None
        prior_art_mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = prior_art_mod
        try:
            spec.loader.exec_module(prior_art_mod)
        finally:
            sys.modules.pop(spec.name, None)

        self.assertEqual(venues.WATCHED_MINER_REPOS, prior_art_mod.WATCHED_MINER_REPOS)
        self.assertEqual(len(venues.WATCHED_MINER_REPOS), len(set(venues.WATCHED_MINER_REPOS)))
        self.assertFalse(any(venues._is_self_github_repo(repo) for repo, _ in venues.WATCHED_MINER_REPOS))

        watched_map = dict(venues.WATCHED_MINER_REPOS)
        self.assertEqual(watched_map["openai/math"], "CONTENTS.md")
        self.assertEqual(watched_map["ObuchiYuki/small-open-problems"], "README.md")
        self.assertEqual(watched_map["xennygrimmato/math"], "README.md")
        self.assertEqual(watched_map["mxym/math"], "README.en.md")
        self.assertEqual(watched_map["anthropics/formal-math"], "README.md")
        self.assertEqual(watched_map["aliuyar1234/verified-math-bounds"], "README.md")
        self.assertEqual(watched_map["aliuyar1234/verified-combinatorics"], "README.md")
        self.assertEqual(watched_map["gokhanmergen/agentic-information-theory"], "README.md")
        self.assertEqual(watched_map["Argus-AiTeam/argus-mathematics"], "open-problems/README.md")
        self.assertEqual(watched_map["1337isnot1337/solved-conjectures"], "CONTENTS.md")
        self.assertEqual(watched_map["elder-plinius/V3R1T4S"], "TROPHY_CASE.md")

        openai_contents_md = (
            "<table><tbody><tr><td>\n\n"
            '<a name="family-382"></a>**382. Arithmetic tensor geometry, periods and transcendence.** '
            "Proves Schanuel's conjecture over C and its p-adic analogue. ([Lean](lean/docs/382.md))\n\n"
            "</td></tr></tbody><tbody><tr><td>\n\n"
            "&emsp;[Schanuel's conjecture](preprints/Schanuels-conjecture-December-11-2026/paper.pdf)\n\n"
            "We prove Schanuel's conjecture.\n\n"
            "</td></tr></tbody></table>\n"
        )
        openai_entries = venues.parse_live_miner_index(openai_contents_md, "openai/math", "CONTENTS.md")
        openai_urls = {entry["url"] for entry in openai_entries}
        self.assertIn(
            "https://github.com/openai/math/blob/main/lean/docs/382.md",
            openai_urls,
        )
        self.assertIn(
            "https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf",
            openai_urls,
        )
        self.assertTrue(
            any("Schanuel's conjecture" in entry["text"] for entry in openai_entries)
        )

        nested_md = "| # | Result |\n|---|---|\n| 1 | [Alon-Jaeger-Tarsi Conjecture in dim 8](3059/) |\n"
        nested_entries = venues.parse_live_miner_index(
            nested_md,
            "Argus-AiTeam/argus-mathematics",
            "open-problems/README.md",
        )
        self.assertEqual(len(nested_entries), 1)
        self.assertEqual(
            nested_entries[0]["url"],
            "https://github.com/Argus-AiTeam/argus-mathematics/tree/main/open-problems/3059",
        )

        custom_en_md = "| Question | What |\n|---|---|\n| Bapat's q-permanent conjecture | [Proof](submissions/bapat/) |\n"
        en_entries = venues.parse_live_miner_index(custom_en_md, "mxym/math", "README.en.md")
        self.assertEqual(len(en_entries), 1)
        self.assertEqual(
            en_entries[0]["url"],
            "https://github.com/mxym/math/tree/main/submissions/bapat",
        )


if __name__ == "__main__":
    unittest.main()
