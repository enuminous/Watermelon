"""Exercise the released single-file lab offline using Chromium and Playwright."""
import itertools
import os
from pathlib import Path
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]

with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=os.getenv('CHROME_BIN') or 'google-chrome',
        args=['--no-sandbox','--single-process','--no-zygote'])
    page = browser.new_page(offline=True, viewport={'width':1180,'height':900})
    errors = []
    page.on('pageerror', lambda err: errors.append(str(err)))
    page.goto((ROOT/'index.html').as_uri())
    assert page.locator('#critical').inner_text() == '3.080807'
    for settings in itertools.product(('0.04','0.08','0.12'),('0.16','0.20','0.24'),
                                      ('0.5','1','2'),('3','3.07','3.08','3.081','5')):
        page.evaluate("""s => {['gamma','omega','width','kick'].forEach((id,i) =>
            document.getElementById(id).value=s[i]); document.getElementById('kick')
            .dispatchEvent(new Event('change'));}""", settings)
        assert page.locator('#state').inner_text() and page.locator('#caption').inner_text()
    page.locator('#reset').click()
    for kick, label in [('3.08','Gap'),('3.081','Shell-return')]:
        page.locator('#kick').select_option(kick)
        assert label in page.locator('#state').inner_text()
    page.locator('#area').fill('192')
    assert page.locator('#appendix').inner_text() == '4'
    page.set_viewport_size({'width':375,'height':810})
    assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
    assert not errors, errors
    browser.close()
print('135 offline browser cases, two threshold controls, area response and mobile layout passed.')
