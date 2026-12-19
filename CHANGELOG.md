# Changelog

<!--
When cutting a new release, update THREE places in this file:

1. Rename [Unreleased] to [X.Y.Z] with today's date (above), and add a fresh empty [Unreleased] section above it.
2. Update the reference links at the very bottom of this file:
    - Change [Unreleased] to compare the new tag against HEAD.
    - Add [X.Y.Z] comparing the new tag against the previous tag.
3. After the PR is merged, push the release tag. Pull main first so HEAD is the merge commit:

    ```console
    git checkout main && git pull origin main
    git tag vX.Y.Z && git push origin vX.Y.Z
    ```

   Pushing the tag triggers `.github/workflows/release.yml`, which checks that the tag matches `version` in `lakefile.toml`, builds with `--wfail`, runs the tests, extracts this file's `[X.Y.Z]` section, and creates the GitHub Release from it automatically. Do not run `gh release create` manually; it would create the Release with hand-pasted notes instead of the CHANGELOG-derived ones.
-->

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.1.0] - 2026-12-19

### Added

- `Urllib.Url`, `Urllib.Url.Parser`, `Urllib.Url.Setters`: the URL record, serializer, getters, `origin`, the basic URL parser (with the state override), the setters of the URL API, and the helpers `canParse`, `join`, `hasCredentials`, `cannotHaveCredentials`, `pathSegments`, and `searchParams`; all 899 tests of `urltestdata.json`, all 278 tests of `setters_tests.json`, and all 87 tests of `toascii.json` pass
- `Urllib.SearchParams`: `ofString`, `size`, `append`, `delete`, `get`, `getAll`, `has`, `set`, `sort` (stable, by UTF-16 code units), and `toString`, plus the binding to a URL through `Url.updateSearchParams`, `Url.withSearchParams`, and `Url.searchParams`
- `Urllib.FormUrlencoded`: `application/x-www-form-urlencoded` parse and serialize
- `Urllib.Idna`, `Urllib.Unicode.*`: UTS #46 `toAscii` and `toUnicode` over generated Unicode 18.0.0 tables, with NFC, Bidi, and ContextJ checks; every line of `IdnaTestV2.txt` passes except two lines with unpaired surrogates
- `Urllib.UrlPattern`, `Urllib.Regex`: URL Pattern construction, matching, `hasRegExpGroups`, `generate`, and `compareComponent`, backed by a JavaScript regular expression subset; 365 of 369 tests of `urlpatterntestdata.json` pass (4 carry a lone surrogate), plus the compare and generate data
- `Urllib.Host`: host parser and serializer for domain, IPv4, IPv6, opaque, and empty hosts
- `Urllib.PercentEncoding`: the percent-encode sets, UTF-8 and byte-sequence percent-encoding, percent-decoding, and strict and replacing UTF-8 decoding
- `Urllib.Punycode`: RFC 3492 `encode` and `decode` over code points
- Machine-checked properties, listed in `docs/guarantees.md`: the Punycode round trip, the percent-encoding round trip and well-formedness, the IPv4, IPv6, and form-urlencoded round trips, the properties of `SearchParams.sort`, the UTS #46 idempotence, and the serializer layout of `Url`

---

[Unreleased]: <https://github.com/connect0459/urllib-lean/compare/v0.1.0...HEAD>
[0.1.0]: <https://github.com/connect0459/urllib-lean/releases/tag/v0.1.0>
