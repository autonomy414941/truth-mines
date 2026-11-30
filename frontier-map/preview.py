"""Write a self-contained preview of the map page, for a look at it in any browser.

    python3 frontier-map/preview.py > map-preview.html

The page is written for a host that supplies its data and styles. The preview stands in for that
host with the data files of this directory and plain default styles, so it shows the content and
catches script errors, and it does not show the final look.
"""
import csv
import json
import sys
from pathlib import Path

HERE = Path(__file__).parent
HOST = """<!doctype html>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Outside frontier map (preview)</title>
<style>
:root { --color-fg: #1a1a18; --color-fg-muted: #6b6a65; --color-bg: #faf9f5; --color-panel: #fff;
  --color-border-line: #dedcd3; --color-bad: #b3261e; --cds-text-secondary: #6b6a65; --cds-border: #dedcd3;
  --cds-surface-popover: #fff; --cds-shadow-popover: 0 2px 8px rgba(0,0,0,.15); --cds-radius: 8px;
  --cds-gap-xs: 4px; --cds-gap-sm: 8px; --cds-gap-md: 12px; --cds-gap-xl: 32px;
  --cds-pad-xs: 4px; --cds-pad-sm: 8px; --cds-pad-lg: 16px;
  --cds-font-size-caption: 12px; --cds-font-size-body: 14px; --cds-font-size-heading: 18px; --cds-font-size-title: 28px;
  --cds-font-weight-medium: 500; --font-anthropic-sans: system-ui, sans-serif; --font-anthropic-serif: Georgia, serif; }
body { margin: 0; padding: 16px; background: var(--color-bg); }
#dash-root { max-width: 960px; margin: 0 auto; }
</style>
<div id="dash-root">__PAGE__</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/d3/7.9.0/d3.min.js"></script>
<script>
window.dash = (function () {
  var sets = __DATA__, draws = {}, watchers = [];
  function run(name) {
    document.querySelectorAll('[data-draw="' + name + '"]').forEach(function (el) { draws[name](el); });
  }
  function all() { watchers.forEach(function (fn) { fn(); }); Object.keys(draws).forEach(run); }
  window.addEventListener("load", all);
  window.addEventListener("resize", all);
  return {
    colors: ["#3b6fd4", "#d97757", "#5a9e6f"],
    data: function (id) {
      return sets[id] ? { status: "ok", data: sets[id] } : { status: "missing", data: [] };
    },
    draw: function (name, fn) { if (fn) draws[name] = fn; else run(name); },
    onData: function (fn) { watchers.push(fn); fn(); }
  };
})();
</script>
<script>__SCRIPT__</script>
"""


def main():
    page = (HERE / "page.html").read_text(encoding="utf-8")
    body, script = page.split("<script>", 1)
    script = script.rsplit("</script>", 1)[0]
    data = {}
    for path in sorted((HERE / "data").glob("*.csv")):
        with open(path, newline="", encoding="utf-8") as f:
            data[path.stem] = [{k: (v if v != "" else None) for k, v in row.items()} for row in csv.DictReader(f)]
    out = HOST.replace("__PAGE__", body).replace("__DATA__", json.dumps(data).replace("</", "<\\/"))
    sys.stdout.write(out.replace("__SCRIPT__", script))


if __name__ == "__main__":
    main()
